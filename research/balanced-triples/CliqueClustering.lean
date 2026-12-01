import CliqueCoverTriples
import IncidenceCoverGap

/-! Clique-transversal thresholds and squared-error clustering for the very same triples. -/

namespace CliqueClustering

open BalancedMeans BinaryTripleObjective IncidenceTripleObjective IncidenceCoverGraph
open CliqueCoverSubdivision

variable {q : ℕ} (row : Fin (q * 3) → Fin 3 → Fin (q * 3))

private theorem balance (q : ℕ) : q*3*3 + (q*3 + q*3) = q*5*3 := by omega

noncomputable def graphBudget : ℕ := 2*q + Fintype.card (Conflict row)

private theorem cover_graph_iff (distinct : ∀ c, Function.Injective (row c)) :
    ExactCover row ↔ (conflictSubdivision row).cliqueTransversalNumber ≤ graphBudget row := by
  have exact := exactCover_iff_clique_threshold row q (Fintype.card_fin _)
    (by simp only [Fintype.card_fin]; omega) distinct
  have cnt : Fintype.card (Fin (q*3)) - q = 2*q := by rw [Fintype.card_fin]; omega
  unfold IncidenceCoverGraph.ExactCover
  simpa only [cnt,graphBudget] using exact

/-- An exact threshold of 30q in the balanced Euclidean clustering instance and the
clique-transversal threshold in the triangle-free conflict subdivision coincide. -/
theorem sse_iff_clique (distinct : ∀ c, Function.Injective (row c))
    (regular : ∀ b, (occurrences row b).card = 3) :
    (∃ p : Layout (q*5) 3, euclideanEnergy (realPoints (explicitBits row (balance q))) p ≤
      30*(q : ℝ)) ↔ (conflictSubdivision row).cliqueTransversalNumber ≤ graphBudget row := by
  have baseline : (6:ℝ) * ((q*5 : ℕ) : ℝ) = 30*(q:ℝ) := by push_cast; ring
  have cluster := exactCover_iff_explicitSSE row (balance q) distinct regular
  rw [baseline] at cluster
  exact cluster.symm.trans (cover_graph_iff row distinct)

/-- A graph above its budget forces every balanced layout above the positive baseline by
at least 4/3, with a strict cut detecting precisely the same yes-instances. -/
theorem gap_iff_clique (distinct : ∀ c, Function.Injective (row c))
    (regular : ∀ b, (occurrences row b).card = 3) :
    (∃ p : Layout (q*5) 3, euclideanEnergy (realPoints (explicitBits row (balance q))) p <
      30*(q : ℝ)+4/3) ↔ (conflictSubdivision row).cliqueTransversalNumber ≤ graphBudget row := by
  have baseline : (6:ℝ) * ((q*5 : ℕ) : ℝ) = 30*(q:ℝ) := by push_cast; ring
  have cluster := exactCover_iff_below_gap row (balance q) distinct regular
  rw [baseline] at cluster
  exact cluster.symm.trans (cover_graph_iff row distinct)

#print axioms sse_iff_clique
#print axioms gap_iff_clique
end CliqueClustering
