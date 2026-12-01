import Compress
open SimpleGraph Finset
namespace DyadicDetour
variable {V : Type*} {G : SimpleGraph V}

/-- Broersma's circuit characterization of cycles in a line graph.  The
zero-edge trail uniformly handles stars and hence cliques of the line graph. -/
theorem broersma [Finite V] {L : ℕ} (hL : 3 ≤ L) :
    cycleGraph L ⊑ G.lineGraph ↔ ∃ (s : V) (w : G.Walk s s),
      w.IsTrail ∧ w.length ≤ L ∧ L ≤ (dominated w).card := by
  classical
  refine ⟨trail_of_line_cycle hL,?_⟩
  rintro ⟨s,w,hw,lo,hi⟩
  by_cases nil : w = .nil
  · subst w
    let A := dominated (Walk.nil : G.Walk s s)
    let enum := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
    let e : Fin L ↪ G.edgeSet :=
      ((Fin.castLEEmb hi).trans enum.toEmbedding).trans (Function.Embedding.subtype _)
    have meet (i) : s ∈ (e i).val := by
      have h : e i ∈ A := (enum (Fin.castLE hi i)).property
      simpa using (mem_dominated _ _).mp h
    apply from_next e e.injective
    intro i
    have ne : i ≠ next i := (next_adj hL i).ne
    exact lineGraph_adj_iff_exists.mpr ⟨fun eq => ne (e.injective eq),s,meet _,meet _⟩
  · have hn := (show w.IsCircuit from ⟨hw,nil⟩).three_le_length
    apply walk_trail_spectrum w hw hn IsContained.rfl lo
    refine hi.trans (Finset.card_le_card ?_)
    intro e he
    obtain ⟨u,hu,mem⟩ := (mem_dominated _ _).mp he
    obtain ⟨j,hj,hle⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    apply (mem_touched _ _).mpr
    cases j with
    | zero =>
      refine ⟨⟨w.length-1,by omega⟩,?_⟩
      simp only [Nat.sub_add_cancel (show 1 ≤ w.length by omega), Walk.getVert_length]
      simpa [←hj] using mem
    | succ j => exact ⟨⟨j,by omega⟩, hj ▸ mem⟩

end DyadicDetour
#print axioms DyadicDetour.broersma
