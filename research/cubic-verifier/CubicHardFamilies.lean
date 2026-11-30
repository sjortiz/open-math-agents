import CubicProofLanguage
import VerifierEncodingFacts

/-! # Polynomial-time generators witnessing failure of length optimality

A generator may use any binary seed and need only output positive instances. A fixed generator
per candidate system suffices. Its hard seeds need not themselves be efficiently identifiable.
-/

-- The mask decoder and its one-step FinTM2 proof are reproduced from
-- PNPResearch/TypedSubsetSumVerifier.lean (the @Zejzz SUBSET-SUM evidence, Apache-2.0).
namespace PNPResearch.TypedSubsetSumVerifier
open Turing Computability ComplexityTheory BitstringEncoding PolyTimeSqrtH4Proof
/-- The head of a Boolean mask, defaulting to false, together with its tail. -/
def maskUncons : List Bool → Bool × List Bool
  | [] => (false, [])
  | b :: bs => (b, bs)

private abbrev maskUnconsTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ := .peek () (fun _ b => b) <|
    .branch (fun s => s.isSome)
      (.load (fun _ => none) .halt)
      (.push () (fun _ => false) <|
        .push () (fun _ => false) <|
        .push () (fun _ => true) <|
        .load (fun _ => none) .halt)

/-- A nonempty mask already has the encoding of its head-tail pair.
The empty mask is replaced by the fixed default pair in one transition. -/
theorem isPolyTime_maskUncons : IsPolyTime maskUncons := by
  refine ⟨{
    tm := maskUnconsTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun mask => ?_
  }⟩
  change TM2OutputsInTime maskUnconsTM
    ((bitEncode mask).map (Equiv.refl Bool).invFun)
    (some ((bitEncode (maskUncons mask)).map (Equiv.refl Bool).invFun))
    ((1 : Polynomial ℕ).eval (bitEncode mask).length)
  simp only [Equiv.refl, List.map_id, Polynomial.eval_one]
  refine { steps := 1, steps_le_m := le_rfl, evals_in_steps := ?_ }
  change TM2.step maskUnconsTM.m (initList maskUnconsTM (bitEncode mask)) =
    some (haltList maskUnconsTM (bitEncode (maskUncons mask)))
  cases mask with
  | nil =>
    simp [maskUncons, maskUnconsTM, TM2.step, TM2.stepAux, initList, haltList,
      bitEncode_nil, bitEncode_pair, bitEncode_bool, delimit]
    congr 2
  | cons b bs =>
    simp [maskUncons, maskUnconsTM, TM2.step, TM2.stepAux, initList, haltList,
      bitEncode_cons, bitEncode_pair, bitEncode_bool, delimit]
    rfl

end PNPResearch.TypedSubsetSumVerifier

-- The four definitions below are unchanged from ProofSystemTransfer.lean.
namespace ProofSystemTransfer
open ComplexityTheory
abbrev W := List Bool
abbrev System (L : DecisionProblem) (F : W → W) :=
  IsPolyTime F ∧ ∀ x, L x = true ↔ ∃ v, F v = x
abbrev Simulates (F G : W → W) :=
  ∃ s : Polynomial ℕ, ∀ w, ∃ v, F v = G w ∧ v.length ≤ s.eval w.length
abbrev Optimal (L : DecisionProblem) :=
  ∃ F, System L F ∧ ∀ G, System L G → Simulates F G

end ProofSystemTransfer

namespace CubicHardFamilies

open ComplexityTheory ProofSystemTransfer PolyTimeSqrtH4Proof
open PNPResearch.TypedSubsetSumVerifier (maskUncons isPolyTime_maskUncons)

/-- Every numerical quantity on a bounded set of binary words admits a finite upper bound. -/
private theorem finite_bound (n : ℕ) (f : W → ℕ) : ∃ b, ∀ w : W, w.length ≤ n → f w ≤ b := by
  induction n generalizing f with
  | zero =>
    refine ⟨f [], fun w hw => ?_⟩
    have e : w = [] := by simpa using hw
    simp [e]
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih (fun w => f (false :: w))
    obtain ⟨c, hc⟩ := ih (fun w => f (true :: w))
    refine ⟨max (f []) (max b c), ?_⟩
    rintro (_ | ⟨i,w⟩) hw
    · exact le_max_left _ _
    · have h : w.length ≤ n := by simpa using hw
      cases i
      · exact (hb w h).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hc w h).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The source and output lengths may both be required to escape any finite cutoff. -/
def Escapes (F G : W → W) : Prop :=
  ∀ (p : Polynomial ℕ) (n : ℕ), ∃ w : W, n ≤ w.length ∧ n ≤ (G w).length ∧
    ∀ v : W, F v = G w → p.eval w.length < v.length

private theorem escapes_of_no_simulation {L : DecisionProblem} {F G : W → W} (hF : System L F)
    (sound : ∀ w, L (G w) = true) (fail : ¬ Simulates F G) : Escapes F G := by
  classical
  let proof (x : W) := if h : L x = true then ((hF.2 x).mp h).choose else []
  have hp (x : W) (hx : L x = true) : F (proof x) = x := by
    simpa [proof, hx] using ((hF.2 x).mp hx).choose_spec
  intro p n
  obtain ⟨a, ha⟩ := finite_bound n (fun w => (proof (G w)).length)
  obtain ⟨b, hb⟩ := finite_bound n (fun x => (proof x).length)
  by_contra! h
  apply fail
  refine ⟨p + Polynomial.C (max a b), fun w => ?_⟩
  rw [Polynomial.eval_add, Polynomial.eval_C]
  by_cases hw : n ≤ w.length
  · by_cases hg : n ≤ (G w).length
    · obtain ⟨v, hv, hs⟩ := h w hw hg
      exact ⟨v, hv, by omega⟩
    · have hh := hb (G w) (by omega)
      exact ⟨proof (G w), hp _ (sound w), by omega⟩
  · have hh := ha w (by omega)
    exact ⟨proof (G w), hp _ (sound w), by omega⟩

/-- The optimality test can use polynomial-time generators that cover only part of L. -/
theorem no_optimal_iff_generators (L : DecisionProblem) :
    ¬ Optimal L ↔ ∀ F : W → W, System L F →
      ∃ G : W → W, IsPolyTime G ∧ (∀ w, L (G w) = true) ∧ Escapes F G := by
  classical
  constructor
  · intro bad F hF
    have h : ¬∀ G, System L G → Simulates F G := fun opt => bad ⟨F, hF, opt⟩
    obtain ⟨G, h⟩ := Classical.not_forall.mp h
    obtain ⟨hG, fail⟩ := Classical.not_imp.mp h
    have sound (w : W) := (hG.2 (G w)).mpr ⟨w, rfl⟩
    exact ⟨G, hG.1, sound, escapes_of_no_simulation hF sound fail⟩
  · rintro families ⟨F, hF, opt⟩
    obtain ⟨G, hG, sound, hard⟩ := families F hF
    let H (w : W) := let t := maskUncons w; if t.1 then G t.2 else F t.2
    have timeH : IsPolyTime H := by
      have htail := isPolyTime_comp isPolyTime_maskUncons isPolyTime_snd
      exact isPolyTime_ite (isPolyTime_comp isPolyTime_maskUncons isPolyTime_fst)
        (isPolyTime_comp htail hG) (isPolyTime_comp htail hF.1)
    have sys : System L H := by
      refine ⟨timeH, fun x => ⟨?_, ?_⟩⟩
      · intro hx
        obtain ⟨v, rfl⟩ := (hF.2 x).mp hx
        exact ⟨false :: v, rfl⟩
      · rintro ⟨v, rfl⟩
        dsimp only [H]
        split
        · exact sound _
        · exact (hF.2 _).mpr ⟨_, rfl⟩
    obtain ⟨s, hs⟩ := opt H sys
    obtain ⟨w, _, _, lower⟩ := hard (s.comp (Polynomial.X + 1)) 0
    obtain ⟨v, hv, size⟩ := hs (true :: w)
    have hh := lower v hv
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one] at hh
    exact (Nat.not_lt_of_ge size) hh

/-- The graph-language lower bound in the LeftToSolve proof-system route is exactly this
generator condition; this equivalence itself needs no graph completeness hypothesis. -/
theorem cubic_iff :
    ¬ Optimal CubicProofLanguage.language ↔ ∀ F : W → W, System CubicProofLanguage.language F →
      ∃ G : W → W, IsPolyTime G ∧ (∀ w, CubicProofLanguage.Accepts (G w)) ∧ Escapes F G := by
  simpa only [CubicProofLanguage.language_spec] using no_optimal_iff_generators CubicProofLanguage.language

#print axioms no_optimal_iff_generators
#print axioms cubic_iff

end CubicHardFamilies
