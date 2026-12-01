import Dominating
open SimpleGraph Finset
namespace DyadicDetour
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Version taking a closed mathlib trail directly.  The vertices indexed by
`i+1` are all its vertices, including the starting vertex at the final index. -/
theorem walk_trail_spectrum [Finite V] {s : V} (w : G.Walk s s) (ht : w.IsTrail)
    (hn : 3 ≤ w.length) (hline : G.lineGraph ⊑ H) {L : ℕ} (hlo : w.length ≤ L)
    (hhi : L ≤ (touched (G:=G) (fun i : Fin w.length => w.getVert (i.val+1))).card) :
    cycleGraph L ⊑ H := by
  let edges (i : Fin w.length) : G.edgeSet :=
    ⟨w.edges[i.val]'(by simp), w.edges_subset_edgeSet (List.getElem_mem _)⟩
  have inj : Function.Injective edges := by
    intro i j he
    apply Fin.ext
    exact ht.edges_nodup.getElem_inj_iff.mp (congrArg Subtype.val he)
  refine closed_trail_spectrum hn _ ⟨edges,inj⟩ ?_ ?_ hline hlo hhi
  · intro i
    change w.getVert (i.val+1) ∈ w.edges[i.val]'_
    rw [Walk.getElem_edges]
    simp
  · intro i
    change w.getVert (i.val+1) ∈ w.edges[(next i).val]'_
    rw [Walk.getElem_edges]
    suffices w.getVert (i.val+1) = w.getVert (next i).val by rw [this]; simp
    rw [val_next]
    split_ifs with h
    · rfl
    · rw [show i.val+1 = w.length by omega]
      simp

end DyadicDetour
#print axioms DyadicDetour.walk_trail_spectrum
