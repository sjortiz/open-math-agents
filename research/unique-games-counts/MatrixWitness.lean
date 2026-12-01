import MatrixSourceAdapter
import OAI.Computability.UniqueGames.Decoding.MatrixGapFromInverseLemmas
import OAI.Computability.UniqueGames.Machines.MachineSingleOrbitBridgeLemmas

/-! Apply the published parameter and machine theorems to the catalogue target. -/

namespace MatrixCatalogueAdapter

open OAI.UniqueGamesTheorem
open OAI.UniqueGamesTheorem.Foundations.Games

theorem actual_parity_eq_upstream (S : Reduction.ActualSource.Source) :
    Clean.IncidenceGap.parityValue (Decoder.ActualAdviceUpper.sourceIncidence S)
      (FiniteDistribution.uniform (Fin S.occurrences)) = actualParityValue S := by
  have score (a : Fin S.variables → Bool) :
      Clean.IncidenceGap.paritySuccess (Decoder.ActualAdviceUpper.sourceIncidence S)
        (FiniteDistribution.uniform (Fin S.occurrences)) a =
      ∑ i : Fin S.occurrences, if decide (Soundness.IncidenceExtraction.xorTriple
        (fun j => a ((actualIncidence S).name i j)) = (actualIncidence S).rhs i)
        then 1 / (Fintype.card (Fin S.occurrences) : ℝ) else 0 := by
    unfold Clean.IncidenceGap.paritySuccess FiniteDistribution.probability
    apply Finset.sum_congr rfl
    intro i _
    rfl
  unfold Clean.IncidenceGap.parityValue actualParityValue
  apply le_antisymm
  · apply Finset.sup'_le
    intro a _
    rw [score]
    simp only [Finset.le_sup'_iff, Finset.mem_univ, true_and]
    exact ⟨a, le_rfl⟩
  · apply Finset.sup'_le
    intro a _
    rw [← score]
    simp only [Finset.le_sup'_iff, Finset.mem_univ, true_and]
    exact ⟨a, le_rfl⟩

theorem certificate_exists (p : ℚ) (hp : 0 < p) : Nonempty (MatrixCertificate p) := by
  obtain ⟨P⟩ := Decoder.MatrixGap.exists_parameters p hp
  refine ⟨of_encoded_machine p P.k P.s P.k_pos P.s_pos
    (Reduction.Encoding.alphabetEquiv P.s).symm
    (Explicit.MachineSingleOrbitBridge.output P.k P.T)
    (Explicit.MachineSingleOrbitBridge.computableInPolyTime P.k P.T)
    (Explicit.MachineSingleOrbitBridge.workAlphabetFinite P.k P.T) ?_ ?_ ?_⟩
  · intro t
    exact P.output_translations (actualSource t)
  · intro t a ξ hf
    exact P.completeness (actualSource t) a ξ hf
  · intro t hd hs
    exact P.sound (actualSource t) hd (by rwa [actual_parity_eq_upstream])

theorem registered_H1_of_upstream :
    OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 :=
  registered_H1 certificate_exists

#print axioms actual_parity_eq_upstream
#print axioms certificate_exists
#print axioms registered_H1_of_upstream

end MatrixCatalogueAdapter
