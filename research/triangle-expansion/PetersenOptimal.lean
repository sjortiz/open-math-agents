import Identification
import PetersenTight

/-! The exact optimum of the parity-cover formulation on the Petersen graph. -/
namespace TriangleTransfer
/-- The least possible number of defective vertices in a Petersen parity cover is exactly one. -/
theorem petersen_exactly_one :
    (∀ J, IsParityCover petGraph J →
      0 < {v : Fin 10 | ∃ i, OMA.S_arxiv_2504_19201.degreeIn petGraph (J i) v = 3}.ncard) ∧
    ∃ J, IsParityCover petGraph J ∧
      {v : Fin 10 | ∃ i, OMA.S_arxiv_2504_19201.degreeIn petGraph (J i) v = 3}.ncard = 1 := by
  classical
  have positive (J : Fin 4 → Set (Fin 15)) (h : IsParityCover petGraph J) :
      0 < {v : Fin 10 | ∃ i, OMA.S_arxiv_2504_19201.degreeIn petGraph (J i) v = 3}.ncard := by
    apply (Set.ncard_pos (Set.toFinite _)).mpr
    by_contra missing
    let F (i : Fin 4) := (J i).toFinset
    have deg (i : Fin 4) (v : Fin 10) :
        OMA.S_arxiv_2504_19201.degreeIn petGraph (J i) v = ((petersenStar v) ∩ F i).card := by
      unfold OMA.S_arxiv_2504_19201.degreeIn
      rw [pet_inc]
      have eq : ((petersenStar v : Finset (Fin 15)) : Set (Fin 15)) ∩ J i =
          ↑((petersenStar v) ∩ F i) := by ext e; simp [F]
      rw [eq, Set.ncard_coe_finset]
    have size : ∀ v, (petersenStar v).card = 3 := by decide +kernel
    have one (i : Fin 4) (v : Fin 10) : ((petersenStar v) ∩ F i).card = 1 := by
      have odd := h.2.1 i v (Set.mem_univ _)
      have upper := (Finset.card_le_card (Finset.inter_subset_left :
        (petersenStar v) ∩ F i ⊆ petersenStar v)).trans_eq (size v)
      have ne : OMA.S_arxiv_2504_19201.degreeIn petGraph (J i) v ≠ 3 :=
        fun eq => missing ⟨v,i,eq⟩
      rw [deg] at odd ne
      obtain ⟨k,hk⟩ := odd
      omega
    obtain ⟨e,em⟩ := petersen_four_miss F one
    obtain ⟨i,hi⟩ := (h.2.2 e (Set.mem_univ _)).1
    exact em i ((J i).mem_toFinset.mpr hi)
  refine ⟨positive, ?_⟩
  have col : HasStarMap petGraph petersenStar := by
    exact ⟨id,id,fun v _ => ⟨by rw [Set.image_id]; exact pet_inc v,Function.injective_id.injOn⟩⟩
  obtain ⟨J,hJ,high⟩ := petersen_expansion petGraph col
  have low := positive J hJ
  have card : petGraph.vertexSet.ncard = 10 := by change (Set.univ : Set (Fin 10)).ncard = 10; simp
  rw [card] at high
  exact ⟨J,hJ,by omega⟩

end TriangleTransfer
#print axioms TriangleTransfer.petersen_exactly_one
