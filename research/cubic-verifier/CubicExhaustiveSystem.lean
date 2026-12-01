import CubicWitnessEnumeration
import CubicVerifierTime
import CubicBridgeWitness
import PNPResearch.RawDelimiterParser

/-! # Cook–Reckhow proof systems obtained by padded exhaustive search

A proof contains a claimed word and an unrestricted padding field. A size guard guarantees
that the indices of the padding cover all bounded complement witnesses. Every operation
is polynomial in the actual proof length; that length can be exponential in the claim.
-/

namespace CubicExhaustiveSystem

open ComplexityTheory ProofSystemTransfer CubicVerifierQuantifiers CubicVerifierRange
open PNPResearch.RawDelimiterParser PolyTimeSqrtH4Proof BitstringEncoding

private theorem size_time : IsPolyTime (fun i : ℕ => i.size) := by
  have h := isPolyTime_comp isPolyTime_bitsMSB (isPolyTime_listLength (α := Bool))
  simpa only [List.length_reverse, ← bitEncode_nat_eq,
    PNPResearch.SubsetSumCertificates.nat_bitEncode_length] using h

private def bound (p : Polynomial ℕ) (x : W) := p.eval x.length

private theorem bound_time (p : Polynomial ℕ) : IsPolyTime (bound p) :=
  isPolyTime_comp (f := fun w : W => w.length) (g := fun n => p.eval n)
    isPolyTime_listLength (ProofSystemCompiler.evalPoly p)

private def covers (p : Polynomial ℕ) (z : W × W) : Bool :=
  decide (bound p z.1 + 2 ≤ z.2.length.size)

private theorem covers_spec (p : Polynomial ℕ) (z : W × W) :
    covers p z = true ↔ 2 ^ (bound p z.1 + 1) ≤ z.2.length := by
  simp only [covers, decide_eq_true_eq, ← Nat.lt_size]
  omega

private theorem covers_time (p : Polynomial ℕ) : IsPolyTime (covers p) := by
  have hleft := isPolyTime_comp
    (isPolyTime_pair (isPolyTime_comp (isPolyTime_fst (β := W)) (bound_time p)) (isPolyTime_const 2))
    isPolyTime_addNat
  have hright := isPolyTime_comp (isPolyTime_comp (isPolyTime_snd (α := W))
    (isPolyTime_listLength (α := Bool))) size_time
  have h := isPolyTime_comp (isPolyTime_pair hleft hright) isPolyTime_leNat
  exact h

private def check (p : Polynomial ℕ) (R : W × W → Bool) (decode : ℕ → W)
    (u : (W × W) × ℕ) : Bool :=
  if (decode u.2).length ≤ bound p u.1.1 then !(R (u.1.1, decode u.2)) else true

private theorem check_time (p : Polynomial ℕ) {R : W × W → Bool} (hR : IsPolyTime R)
    {decode : ℕ → W} (hd : IsPolyTime decode) : IsPolyTime (check p R decode) := by
  have hx : IsPolyTime (fun u : (W × W) × ℕ => u.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hw : IsPolyTime (fun u : (W × W) × ℕ => decode u.2) := isPolyTime_comp isPolyTime_snd hd
  have hsize := isPolyTime_comp
    (isPolyTime_pair (isPolyTime_comp hw isPolyTime_listLength) (isPolyTime_comp hx (bound_time p)))
    isPolyTime_leNat
  have hr := isPolyTime_comp (isPolyTime_pair hx hw) hR
  have h := isPolyTime_ite hsize
    (isPolyTime_ite hr (isPolyTime_const false) (isPolyTime_const true)) (isPolyTime_const true)
  convert h using 1
  funext u
  simp [check]

private def sweep (p : Polynomial ℕ) (R : W × W → Bool) (decode : ℕ → W) (z : W × W) : Bool :=
  decide (∀ i : Fin z.2.length, check p R decode (z,i.val) = true)

private theorem sweep_time (p : Polynomial ℕ) {R : W × W → Bool} (hR : IsPolyTime R)
    {decode : ℕ → W} (hd : IsPolyTime decode) : IsPolyTime (sweep p R decode) :=
  forall_time (fun z : W × W => z.2.length) (check p R decode)
    (isPolyTime_comp (f := fun z : W × W => z.2) (g := fun w : W => List.range w.length)
      isPolyTime_snd range_length_time) (check_time p hR hd)

private theorem sweep_spec {p : Polynomial ℕ} {R : W × W → Bool} {decode : ℕ → W}
    (hd : ∀ w : W, ∃ i < 2^(w.length+1), decode i = w) (z : W × W)
    (hc : covers p z = true) :
    sweep p R decode z = true ↔ ¬ ∃ w : W, w.length ≤ bound p z.1 ∧ R (z.1,w) = true := by
  rw [sweep, decide_eq_true_eq]
  constructor
  · rintro all ⟨w, size, ok⟩
    obtain ⟨i, hi, he⟩ := hd w
    have small : i < z.2.length := hi.trans_le
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right size 1)).trans
        ((covers_spec p z).mp hc))
    simpa [check, he, size, ok] using all ⟨i,small⟩
  · intro none i
    by_cases size : (decode i.val).length ≤ bound p z.1
    · have bad : R (z.1,decode i.val) ≠ true := fun h => none ⟨_,size,h⟩
      simp [check, size, Bool.eq_false_iff.mpr bad]
    · simp [check, size]

private def body (p : Polynomial ℕ) (R : W × W → Bool) (decode : ℕ → W) (a : W)
    (z : W × W) : W := if covers p z then (if sweep p R decode z then z.1 else a) else a

def paddedSystem (p : Polynomial ℕ) (R : W × W → Bool) (decode : ℕ → W) (a w : W) : W :=
  body p R decode a (totalUndelimit w).2

private theorem system_from_verifier {L : DecisionProblem} {a : W} (ha : L a = true)
    {p : Polynomial ℕ} {R : W × W → Bool} (hR : IsPolyTime R)
    (claim : ∀ x : W, L x = true ↔ ¬ ∃ w : W, w.length ≤ bound p x ∧ R (x,w) = true)
    {decode : ℕ → W} (ht : IsPolyTime decode) (hd : ∀ w : W, ∃ i < 2^(w.length+1), decode i = w) :
    System L (paddedSystem p R decode a) := by
  have hb : IsPolyTime (body p R decode a) := isPolyTime_ite (covers_time p)
    (isPolyTime_ite (sweep_time p hR ht) isPolyTime_fst (isPolyTime_const a)) (isPolyTime_const a)
  have time := isPolyTime_comp (isPolyTime_comp isPolyTime_totalUndelimit isPolyTime_snd) hb
  refine ⟨time, ?_⟩
  intro x
  constructor
  · intro hx
    let pad := List.replicate (2^(bound p x+1)) false
    let w := delimit x ++ pad
    have parse : totalUndelimit w = (true, (x,pad)) := by simp [w, totalUndelimit_spec, undelimit_delimit]
    have hc : covers p (x,pad) = true := (covers_spec p _).mpr (by simp [pad])
    have good := (sweep_spec hd (x,pad) hc).mpr ((claim x).mp hx)
    exact ⟨w, by simp [paddedSystem, body, parse, hc, good]⟩
  · rintro ⟨w,rfl⟩
    let z := (totalUndelimit w).2
    change L (body p R decode a z) = true
    by_cases hc : covers p z = true
    · by_cases good : sweep p R decode z = true
      · simpa [body, hc, good] using (claim z.1).mpr ((sweep_spec hd z hc).mp good)
      · simpa [body, hc, good] using ha
    · simpa [body, hc] using ha

/-- The per-input computation is polynomial-time even with an arbitrary fixed polynomial
bound on complement witnesses. -/
theorem system_of_enumeration {L : DecisionProblem} (mem : L ∈ coNP) {a : W} (ha : L a = true)
    {decode : ℕ → W} (ht : IsPolyTime decode) (hd : ∀ w : W, ∃ i < 2^(w.length+1), decode i = w) :
    ∃ F, System L F := by
  obtain ⟨p,R,hR,spec⟩ := mem
  have claim (x : W) : L x = true ↔ ¬ ∃ w : W, w.length ≤ bound p x ∧ R (x,w) = true := by
    have h := spec x
    change Bool.not (L x) = true ↔ ∃ w : W, w.length ≤ bound p x ∧ R (x,w) = true at h
    rw [← h]
    cases L x <;> decide
  exact ⟨_, system_from_verifier ha hR claim ht hd⟩

/-- Every nonempty language in the pinned coNP class has a Cook–Reckhow system. -/
theorem system_of_coNP {L : DecisionProblem} (mem : L ∈ coNP) (nonempty : ∃ a, L a = true) :
    ∃ F, System L F := by
  obtain ⟨a, ha⟩ := nonempty
  exact system_of_enumeration mem ha CubicWitnessEnumeration.decode_time
    CubicWitnessEnumeration.exists_index

/-- A fixed accepted graph used for fallback on malformed or unsuccessful proofs. -/
def anchor : W := CubicProofLanguage.encode CubicBridgeWitness.graph

private theorem anchor_mem : CubicProofLanguage.language anchor = true :=
  (CubicProofLanguage.language_spec _).mpr
    ((CubicProofLanguage.accepts_encode_iff CubicBridgeWitness.graph).mpr
      ⟨CubicBridgeWitness.cubic, CubicBridgeWitness.not_three_edge_colorable⟩)


private noncomputable abbrev graphBound : Polynomial ℕ := Polynomial.C 2 * Polynomial.X
private abbrev graphVerifier (z : W × W) := CubicColorCertificate.verifyComplement z.1 z.2

/-- This specific cubic proof system checks all complement certificates up to twice
the claim length by a sweep of the padding field. -/
noncomputable def cubicSystem : W → W := paddedSystem graphBound graphVerifier CubicWitnessEnumeration.decode anchor

private theorem graph_claim (x : W) : CubicProofLanguage.language x = true ↔
    ¬ ∃ w : W, w.length ≤ bound graphBound x ∧ graphVerifier (x,w) = true := by
  rw [show CubicProofLanguage.language x = true ↔ ¬ CubicProofLanguage.language x = false by
    cases CubicProofLanguage.language x <;> decide, ← CubicColorCertificate.verified_complement_iff]
  apply not_congr
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, by simpa [bound, graphBound] using CubicColorCertificate.verified_complement_length_le x w hw, hw⟩
  · rintro ⟨w, _, hw⟩
    exact ⟨w, hw⟩

theorem cubicSystem_spec : System CubicProofLanguage.language cubicSystem :=
  system_from_verifier anchor_mem CubicVerifierTime.verifyComplement_time graph_claim
    CubicWitnessEnumeration.decode_time CubicWitnessEnumeration.exists_index

theorem cubic_has_system : ∃ F, System CubicProofLanguage.language F := ⟨cubicSystem, cubicSystem_spec⟩

private theorem suffix_length (v : W) : (totalUndelimit v).2.2.length ≤ v.length := by
  have h := weight_fold v initial
  change (v.foldl step initial).2.2.1.length + (v.foldl step initial).2.2.2.length ≤
    0 + v.length at h
  unfold totalUndelimit finish
  split
  · dsimp only
    omega
  · simp

/-- Every proof for a nonfallback output of this particular machine contains exponential padding. -/
theorem cubicSystem_length {v x : W} (out : cubicSystem v = x) (other : x ≠ anchor) :
    2 ^ (2*x.length+1) ≤ v.length := by
  let z := (totalUndelimit v).2
  change body graphBound graphVerifier CubicWitnessEnumeration.decode anchor z = x at out
  unfold body at out
  split at out
  next cover =>
    split at out
    next => exact out ▸ (by simpa [bound, graphBound, z] using
      ((covers_spec graphBound z).mp cover).trans (suffix_length v) :
        2 ^ (2*z.1.length+1) ≤ v.length)
    next => exact (other out.symm).elim
  next => exact (other out.symm).elim

/-- Every accepted word has a canonical framed proof of this stated finite length. -/
theorem canonical_proof (x : W) (hx : CubicProofLanguage.language x = true) :
    let pad := List.replicate (2^(2*x.length+1)) false
    cubicSystem (delimit x ++ pad) = x ∧
      (delimit x ++ pad).length = 2*x.length + 1 + 2^(2*x.length+1) := by
  dsimp only
  let pad := List.replicate (2^(2*x.length+1)) false
  have hc : covers graphBound (x,pad) = true := (covers_spec _ _).mpr (by simp [pad, bound, graphBound])
  have good := (sweep_spec CubicWitnessEnumeration.exists_index (x,pad) hc).mpr ((graph_claim x).mp hx)
  constructor
  · change cubicSystem (delimit x ++ pad) = x
    simp [cubicSystem, paddedSystem, body, totalUndelimit_spec, undelimit_delimit, hc, good]
  · simp [length_delimit]

/-- A family whose seeds are compressed enough to beat the explicit padding lower bound
cannot be length-simulated by this exhaustive system. -/
theorem no_simulation_of_short_seeds {G : W → W}
    (h : ∀ p : Polynomial ℕ, ∃ w : W, G w ≠ anchor ∧ p.eval w.length < 2^(2*(G w).length+1)) :
    ¬ Simulates cubicSystem G := by
  rintro ⟨p, hp⟩
  obtain ⟨w, hne, small⟩ := h p
  obtain ⟨v, hv, size⟩ := hp w
  exact (Nat.not_lt_of_ge ((cubicSystem_length hv hne).trans size)) small

#print axioms system_of_enumeration
#print axioms system_of_coNP
#print axioms cubic_has_system
#print axioms cubicSystem_spec
#print axioms cubicSystem_length
#print axioms canonical_proof
#print axioms no_simulation_of_short_seeds

end CubicExhaustiveSystem
