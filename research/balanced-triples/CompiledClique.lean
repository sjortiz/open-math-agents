import CliqueClustering
import TotalClustering

/-! Compare the actual dense compiler to the catalogue clique-transversal invariant. -/

open IncidenceCoverGraph CliqueCoverSubdivision

namespace DenseClustering

/-- For any ordering of a regular exact-cover input, the numerical clustering problem
emitted by the finite Turing machine detects the same threshold as the graph objective. -/
theorem compiled_clustering_iff_transversal (q : ℕ)
    (rows : Fin (q*3) → Fin 3 → Fin (q*3)) (cs : List Column)
    (order : cs.Perm (columns rows)) (injective : ∀ c, Function.Injective (rows c))
    (regularRows : ∀ b, (occurrences rows b).card = 3) :
    accepts (totalMatrix (cs,q)) ↔
      (conflictSubdivision rows).cliqueTransversalNumber ≤ CliqueClustering.graphBudget rows := by
  have valid := (Shape.representation_iff cs q).mpr ⟨rows,injective,order⟩
  have reg := (regular_iff_occurrences rows cs order).mpr regularRows
  have good : regularShape (cs,q) = true := by simp [regularShape,valid,reg]
  rw [totalMatrix,if_pos good,encode_accepts q rows cs order injective regularRows]
  exact CliqueClustering.cover_graph_iff rows injective

#print axioms compiled_clustering_iff_transversal
end DenseClustering
