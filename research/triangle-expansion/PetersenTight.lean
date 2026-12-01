import Templates

/-! The six matchings of the merged Petersen certificate are all the perfect
matchings. Any four miss an edge. A four-set parity cover on Petersen must
therefore have at least one exceptional vertex. -/
namespace TriangleTransfer
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def petersenMatching : Fin 6 → Finset (Fin 15) :=
  ![{0, 4, 8, 10, 11}, {0, 5, 7, 9, 12}, {1, 3, 8, 9, 13}, {1, 5, 6, 11, 14}, {2, 3, 7, 10, 14}, {2, 4, 6, 12, 13}]

/-- Branch on an incident edge only when the next vertex has no chosen edge. -/
private def extensions : List (Fin 10) → Finset (Fin 15) → List (Finset (Fin 15))
  | [], chosen => [chosen]
  | v :: vs, chosen =>
    if ((petersenStar v) ∩ chosen).Nonempty then extensions vs chosen else
      ((List.finRange 15).filter (fun e => e ∈ petersenStar v)).flatMap
        (fun e => extensions vs (insert e chosen))

private theorem extension_exists (F : Finset (Fin 15))
    (matchOne : ∀ v, ((petersenStar v) ∩ F).card = 1)
    (vs : List (Fin 10)) (chosen : Finset (Fin 15)) (sub : chosen ⊆ F) :
    ∃ C ∈ extensions vs chosen, chosen ⊆ C ∧ C ⊆ F ∧
      ∀ v ∈ vs, ((petersenStar v) ∩ C).Nonempty := by
  induction vs generalizing chosen with
  | nil => exact ⟨chosen, by simp [extensions], Finset.Subset.rfl, sub, by simp⟩
  | cons v vs ih =>
    by_cases hit : ((petersenStar v) ∩ chosen).Nonempty
    · obtain ⟨C,hC,lo,hi,dom⟩ := ih chosen sub
      refine ⟨C, by simpa [extensions,hit] using hC,lo,hi,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hit.mono (Finset.inter_subset_inter_left lo)
      · exact dom u hu
    · obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [matchOne v]; decide)
      obtain ⟨hv,hF⟩ := Finset.mem_inter.mp he
      obtain ⟨C,hC,lo,hi,dom⟩ := ih (insert e chosen) (Finset.insert_subset hF sub)
      refine ⟨C, ?_, (Finset.subset_insert _ _).trans lo, hi, ?_⟩
      · simp only [extensions,if_neg hit, List.mem_flatMap]
        exact ⟨e, by simp [hv], hC⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨e,Finset.mem_inter.mpr ⟨hv, lo (Finset.mem_insert_self _ _)⟩⟩
        · exact dom u hu

/-- Classification of all perfect matchings in the same edge order as the expansion templates. -/
theorem petersen_all_matchings (F : Finset (Fin 15))
    (one : ∀ v, ((petersenStar v) ∩ F).card = 1) : ∃ i, F = petersenMatching i := by
  obtain ⟨C,hC,_,sub,dom⟩ := extension_exists F one (List.finRange 10) ∅ (Finset.empty_subset _)
  have touches : ∀ e : Fin 15, ∃ v, e ∈ petersenStar v := by decide +kernel
  have eq : F = C := by
    apply Finset.Subset.antisymm _ sub
    intro e he
    obtain ⟨v,hv⟩ := touches e
    obtain ⟨f,hf⟩ := dom v (List.mem_finRange v)
    obtain ⟨hw,hC'⟩ := Finset.mem_inter.mp hf
    obtain ⟨j,_,unique⟩ := Finset.card_eq_one_iff_existsUnique.mp (one v)
    have eq' := (unique e (Finset.mem_inter.mpr ⟨hv,he⟩)).trans
      (unique f (Finset.mem_inter.mpr ⟨hw,sub hC'⟩)).symm
    exact eq' ▸ hC'
  have checked : (extensions (List.finRange 10) ∅).all (fun A =>
      decide ((∀ v, ((petersenStar v) ∩ A).card = 1) → ∃ i, A = petersenMatching i)) = true := by
    decide +kernel
  subst C
  exact (of_decide_eq_true ((List.all_eq_true.mp checked) F hC)) one

/-- Every four perfect matchings omit some Petersen edge, even if a matching is repeated. -/
theorem petersen_four_miss (F : Fin 4 → Finset (Fin 15))
    (one : ∀ i v, ((petersenStar v) ∩ F i).card = 1) : ∃ e, ∀ i, e ∉ F i := by
  choose idx hi using fun i => petersen_all_matchings (F i) (one i)
  have missed : ∀ a b c d : Fin 6, ∃ e : Fin 15, e ∉ petersenMatching a ∧
      e ∉ petersenMatching b ∧ e ∉ petersenMatching c ∧ e ∉ petersenMatching d := by decide +kernel
  obtain ⟨e,ha,hb,hc,hd⟩ := missed (idx 0) (idx 1) (idx 2) (idx 3)
  refine ⟨e, fun i => ?_⟩
  rw [hi]
  fin_cases i <;> assumption

end TriangleTransfer
#print axioms TriangleTransfer.petersen_all_matchings
#print axioms TriangleTransfer.petersen_four_miss
