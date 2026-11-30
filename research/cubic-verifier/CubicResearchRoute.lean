import CubicHardFamilies
import CubicVerifierTime
import ProofSystemCompiler
import CubicBridgeWitness

/-! The remaining proof-length hypothesis for the two catalogue separations. -/
namespace CubicResearchRoute

open ComplexityTheory ProofSystemTransfer

/-- Hard generators for every candidate system on the fixed cubic language suffice
for both separations. The membership hypothesis is supplied by the checked verifier. -/
theorem separations_of_hard_generators
    (families : ∀ F : W → W, System CubicProofLanguage.language F →
      ∃ G : W → W, IsPolyTime G ∧ (∀ w, CubicProofLanguage.Accepts (G w)) ∧
        CubicHardFamilies.Escapes F G) : NP ≠ coNP ∧ P ≠ NP :=
  ProofSystemCompiler.separations_of_H2 ⟨CubicProofLanguage.language,
    CubicVerifierTime.cubic_language_mem_coNP, CubicBridgeWitness.nonempty,
    CubicHardFamilies.cubic_iff.mpr families⟩

#print axioms separations_of_hard_generators

end CubicResearchRoute
