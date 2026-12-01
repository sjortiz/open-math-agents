import PetBase

/-! Simple-graph no-four certificate using the finite classification and labels of PetersenTight and Identification in the triangle-expansion archive. -/
open SimpleGraph BergeFulkersonConjecture
namespace PetersenSplice
/-- The exact star table used in the registered triangle-expansion reduction. -/
def petersenStar : Fin 10 → Finset (Fin 15) :=
  ![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {6, 9, 10}, {3, 11, 12}, {0, 13, 14}, {7, 11, 13}, {4, 9, 14}, {1, 10, 12}, {2, 5, 8}]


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


private def petV : Fin 10 → PetersenVertex :=
  ![⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{1, 2}, by decide⟩, ⟨{0, 3}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{2, 3}, by decide⟩, ⟨{0, 4}, by decide⟩, ⟨{1, 4}, by decide⟩, ⟨{2, 4}, by decide⟩, ⟨{3, 4}, by decide⟩]

private def petEnds : Fin 15 → Fin 10 × Fin 10 :=
  ![(0, 5), (0, 8), (0, 9), (1, 4), (1, 7), (1, 9), (2, 3), (2, 6), (2, 9), (3, 7), (3, 8), (4, 6), (4, 8), (5, 6), (5, 7)]

private def petEdge (e : Fin 15) : Sym2 PetersenVertex := s(petV (petEnds e).1, petV (petEnds e).2)

/-- Identify the fifteen template labels with the actual edges and each indexed star. -/
theorem registered_labels : ∃ (v : Fin 10 → PetersenVertex) (e : Fin 15 → Sym2 PetersenVertex),
    Function.Injective e ∧ ∀ x, (petersenStar x).image e = petersenGraph.incidenceFinset (v x) := by
  refine ⟨petV,petEdge,?_,?_⟩
  · change ∀ a b : Fin 15, petEdge a = petEdge b → a = b
    decide +kernel
  · decide +kernel

private theorem edge_enumeration : ∀ v y, petersenGraph.Adj (petV v) y →
    ∃ e, (e ∈ petersenStar v ∧ petEdge e = s(petV v,y)) ∧
       ∀ f, (f ∈ petersenStar v ∧ petEdge f = s(petV v,y)) → f=e := by decide +kernel

theorem no_four : ¬ ∃ F : Fin 4 → petersenGraph.Subgraph, (∀ i, (F i).IsPerfectMatching) ∧
    ∀ e∈petersenGraph.edgeSet, ∃ i, e ∈ (F i).edgeSet := by
  classical
  rintro ⟨F,pm,cover⟩
  let H (i : Fin 4) := Finset.univ.filter (fun e => petEdge e ∈ (F i).edgeSet)
  have enumerable := edge_enumeration
  have touches : ∀ v e, e ∈ petersenStar v → ∃ y, petEdge e = s(petV v,y) := by decide +kernel
  have one i v : ((petersenStar v) ∩ H i).card = 1 := by
    obtain ⟨y,hy,uniq⟩ := Subgraph.isPerfectMatching_iff.mp (pm i) (petV v)
    obtain ⟨e,⟨atV,ee⟩,eq⟩ := enumerable v y ((F i).adj_sub hy)
    apply Finset.card_eq_one_iff_existsUnique.mpr
    refine ⟨e,Finset.mem_inter.mpr ⟨atV,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ee ▸ hy⟩⟩,?_⟩
    intro f hf
    obtain ⟨inside,chosen⟩ := Finset.mem_inter.mp hf
    obtain ⟨z,he⟩ := touches v f inside
    have hz := (Finset.mem_filter.mp chosen).2
    rw [he] at hz
    exact eq f ⟨inside,by rwa [uniq z hz] at he⟩
  obtain ⟨e,miss⟩ := petersen_four_miss H one
  have edges : ∀ j, petEdge j ∈ petersenGraph.edgeSet := by decide +kernel
  obtain ⟨i,hi⟩ := cover _ (edges e)
  exact miss i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

def leftVertex : PetersenVertex := ⟨{1,2},by decide⟩
def rightVertex : PetersenVertex := ⟨{3,4},by decide⟩

theorem joined : petersenGraph.Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨leftVertex,fun x => ?_⟩
  have all : ∀ v : PetersenVertex, leftVertex=v ∨ petersenGraph.Adj leftVertex v ∨
      ∃ w, petersenGraph.Adj leftVertex w ∧ petersenGraph.Adj w v := by decide +kernel
  rcases all x with rfl|edge|⟨w,aw,wx⟩
  · exact .rfl
  · exact edge.reachable
  · exact aw.reachable.trans wx.reachable

end PetersenSplice
#print axioms PetersenSplice.no_four
#print axioms PetersenSplice.joined

#print axioms PetersenSplice.registered_labels
