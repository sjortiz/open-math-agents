import CubicExhaustiveSystem
import CubicHardFamilies

/-! A system can absorb any fixed sound generator, or all sections of a single
polynomial-time evaluator. In the family construction the proof length is exactly
the seed length plus twice the index length plus two bits. -/

namespace CubicGeneratorAbsorption

open ComplexityTheory ProofSystemTransfer PolyTimeSqrtH4Proof CubicHardFamilies
open PNPResearch.TypedSubsetSumVerifier (maskUncons isPolyTime_maskUncons)
open PNPResearch.RawDelimiterParser BitstringEncoding

def tagged (F G : W → W) (w : W) : W :=
  let t := maskUncons w
  if t.1 then G t.2 else F t.2

theorem tagged_system {L : DecisionProblem} {F G : W → W} (hF : System L F)
    (hG : IsPolyTime G) (sound : ∀ w, L (G w) = true) : System L (tagged F G) := by
  constructor
  · have tail := isPolyTime_comp isPolyTime_maskUncons isPolyTime_snd
    exact isPolyTime_ite (isPolyTime_comp isPolyTime_maskUncons isPolyTime_fst)
      (isPolyTime_comp tail hG) (isPolyTime_comp tail hF.1)
  · intro x
    constructor
    · intro hx
      obtain ⟨v, rfl⟩ := (hF.2 x).mp hx
      exact ⟨false :: v, rfl⟩
    · rintro ⟨v, rfl⟩
      dsimp only [tagged]
      split
      · exact sound _
      · exact (hF.2 _).mpr ⟨_, rfl⟩

theorem no_escape_of_additive_proofs {F G : W → W} (k : ℕ)
    (h : ∀ w, ∃ v, F v = G w ∧ v.length ≤ w.length + k) : ¬ Escapes F G := by
  intro hard
  obtain ⟨w, _, _, lower⟩ := hard (Polynomial.X + Polynomial.C k) 0
  obtain ⟨v, e, size⟩ := h w
  exact (Nat.not_lt_of_ge size) (by simpa using lower v e)

theorem fixed_generator (G : W → W) (hG : IsPolyTime G)
    (sound : ∀ w, CubicProofLanguage.Accepts (G w)) :
    ∃ F, System CubicProofLanguage.language F ∧
      (∀ w, F (true :: w) = G w) ∧ ¬ Escapes F G := by
  refine ⟨tagged CubicExhaustiveSystem.cubicSystem G,
    tagged_system CubicExhaustiveSystem.cubicSystem_spec hG
      (fun w => (CubicProofLanguage.language_spec _).2 (sound w)), fun _ => rfl, ?_⟩
  exact no_escape_of_additive_proofs 1 (fun w => ⟨true :: w, rfl, le_rfl⟩)

theorem uniform_family (E : W × W → W) (hE : IsPolyTime E)
    (sound : ∀ t, CubicProofLanguage.Accepts (E t)) :
    ∃ F, System CubicProofLanguage.language F ∧
      (∀ i w, F (true :: (delimit i ++ w)) = E (i,w)) ∧
      ∀ i, ¬ Escapes F (fun w => E (i,w)) := by
  let G (v : W) := E (totalUndelimit v).2
  have hG : IsPolyTime G :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_totalUndelimit isPolyTime_snd) hE
  obtain ⟨F, sys, codes, _⟩ := fixed_generator G hG (fun v => sound _)
  have code (i w : W) : F (true :: (delimit i ++ w)) = E (i,w) := by
    rw [codes]
    simp [G, totalUndelimit_spec, undelimit_delimit]
  refine ⟨F, sys, code, fun i => no_escape_of_additive_proofs (2 * i.length + 2) ?_⟩
  intro w
  exact ⟨true :: (delimit i ++ w), code i w, by simp [length_delimit]; omega⟩

#print axioms tagged_system
#print axioms no_escape_of_additive_proofs
#print axioms fixed_generator
#print axioms uniform_family

end CubicGeneratorAbsorption
