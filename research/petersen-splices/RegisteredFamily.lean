import ExactOneFamily
import SimpleEncoding

/-! Exact expansion number on an infinite family inside the two remaining catalogue conditions. -/

open SimpleGraph BergeFulkersonConjecture OMA.S_arxiv_2504_19201 StarMatching
open TriangleTransfer.SimpleEncoding

namespace PetersenDefect

/-- Both residual restrictions and the sharp one-vertex optimum hold on the same finite
graph in the precise multigraph language used by the registered triangle-expansion problem. -/
theorem registered_family_exactly_one (r : ℕ) :
    ∃ (m : ℕ) (G : Graph (Fin (62+4*r)) (Fin m)),
      G.vertexSet = Set.univ ∧
      (∀ j x, ¬ G.IsLoopAt j x) ∧
      (∀ x ∈ G.vertexSet, (G.incidenceSet x).ncard = 3) ∧ Bridgeless G ∧
      (¬ ∃ (φ : Fin m → Fin 15) (c : Fin (62+4*r) → Fin 10), ∀ x ∈ G.vertexSet,
        φ '' G.incidenceSet x = ↑(PetersenSplice.petersenStar (c x)) ∧ Set.InjOn φ (G.incidenceSet x)) ∧
      (¬ ∃ J : Fin 4 → Set (Fin m), (∀ i, J i ⊆ G.edgeSet) ∧
        (∀ i, ∀ x ∈ G.vertexSet, degreeIn G (J i) x = 1) ∧ ∀ j ∈ G.edgeSet, ∃ i, j ∈ J i) ∧
      (∀ J, IsParityCover G J → 0 < {x | ∃ i, degreeIn G (J i) x = 3}.ncard) ∧
      ∃ J, IsParityCover G J ∧ {x | ∃ i, degreeIn G (J i) x = 3}.ncard = 1 := by
  classical
  obtain ⟨V,_,_,G,_,card,_,cubic,hb,noColor,_,_,⟨z,F,_,ordinary,special,counts⟩,noFour⟩ :=
    G52Matching.residual_family_exact_one r
  let v : Fin (62+4*r) ≃ V := Fintype.equivOfCardEq (by rw [Fintype.card_fin,card])
  let e := (Fintype.equivFin (Sym2 V)).symm
  let K := indexed G v e
  have degree (x : V) : (G.neighborSet x).ncard = 3 := by
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card,SimpleGraph.card_neighborSet_eq_degree,cubic]
  refine ⟨_,K,rfl,loopless G v e,fun x _ => (incidence_size G v e x).trans (degree _),
    bridgeless G v e hb,?_,?_,positive_of_no_four G v e degree noFour,?_⟩
  · intro color
    obtain ⟨w,edge,inj,target⟩ := PetersenSplice.registered_labels
    exact noColor (coloring G v e petersenGraph _ w edge inj target color)
  · rintro ⟨J,sub,ones,cover⟩
    exact noFour (perfect_of_degree_one G v e J sub (fun i x => ones i x (Set.mem_univ _)) cover)
  · have cover (d : Sym2 V) (hd : d ∈ G.edgeSet) :
        (∃ i, d ∈ (F i).edgeSet) ∧ {i : Fin 4 | d ∈ (F i).edgeSet}.ncard ≤ 2 := by
      let S := Finset.univ.filter fun i : Fin 4 => d ∈ (F i).edgeSet
      have hs : {i : Fin 4 | d ∈ (F i).edgeSet} = ↑S := by ext i; simp [S]
      have cases : S.card = 1 ∨ S.card = 2 := counts d hd
      have pos : 0 < S.card := by omega
      obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
      refine ⟨⟨i,(Finset.mem_filter.mp hi).2⟩,?_⟩
      rw [hs,Set.ncard_coe_finset]
      omega
    obtain ⟨J,hJ,num⟩ := of_one_defect G v e z F (degree _) ordinary special cover
    exact ⟨J,hJ,by rw [num,Set.ncard_singleton]⟩

end PetersenDefect

#print axioms PetersenDefect.registered_family_exactly_one
