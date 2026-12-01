import Flat

open SimpleGraph
namespace DyadicHamilton
variable {V : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (s t : V)

instance subDecidable : DecidableRel (sub G).Adj := by
  rintro (a|a) (b|b) <;> dsimp [sub,adj] <;> infer_instance

instance flatEarDecidable (m : ℕ) : DecidableRel (flatEar G s m).Adj := by
  rintro (a|a) (b|b) <;> dsimp [flatEar,flatAdj] <;> infer_instance

instance gadgetDecidable (m : ℕ) : DecidableRel (flatGadget G s t m).Adj := by
  unfold flatGadget
  infer_instance

omit [DecidableEq V] in
theorem flat_size [Fintype V] (m : ℕ) :
    Fintype.card (Point G ⊕ Fin m) = Fintype.card V + 2*G.edgeFinset.card + m := by
  simp [Point,G.dart_card_eq_twice_card_edges]

omit [DecidableEq V] in
theorem polynomial_size [Fintype V] (s : V) :
    let n := Fintype.card V
    Fintype.card (Point G ⊕ Fin (padding n)) ≤ n*n+13*n := by
  let n := Fintype.card V
  have hn : 0<n := Fintype.card_pos_iff.mpr ⟨s⟩
  have h := (bounds hn).2
  have darts := Fintype.card_le_of_injective _ (Dart.toProd_injective (G := G))
  rw [Fintype.card_prod] at darts
  change Fintype.card (Point G ⊕ Fin (padding n)) ≤ _
  rw [flat_size, ← G.dart_card_eq_twice_card_edges]
  unfold padding
  change Fintype.card G.Dart ≤ n*n at darts
  change n+Fintype.card G.Dart+(Q n-3*(n-1)-1) ≤ n*n+13*n
  omega

/-- The second chain vertex has precisely the first and third chain vertices as neighbors. -/
theorem degree_two [Fintype V] {m : ℕ} (hm : 3 ≤ m) :
    ∃ v, (flatGadget G s t m).degree v = 2 := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  let c : Fin m := ⟨2,by omega⟩
  let K := flatGadget G s t m
  have ht : flatTip (old G s) m = .inr a := by cases m with
    | zero => omega
    | succ => rfl
  have hbc : b ≠ a := by intro e; have := congrArg Fin.val e; contradiction
  have hac : a ≠ c := by intro e; have := congrArg Fin.val e; contradiction
  have nbr : K.neighborFinset (.inr b) = {Sum.inr a,Sum.inr c} := by
    ext x
    rw [K.mem_neighborFinset]
    change (flatEar (sub G) (old G s) m ⊔ edge (flatTip (old G s) m) (.inl (old G t))).Adj (.inr b) x ↔ _
    rw [sup_adj,edge_adj,ht]
    cases x with
    | inl x =>
      change ((x = old G s ∧ b.val+1=m) ∨ _) ↔ _
      simp [hbc,b,a]
      omega
    | inr j =>
      change ((b.val+1=j.val ∨ j.val+1=b.val) ∨ _) ↔ _
      simp only [Sum.inr.injEq,Sum.inr_ne_inl,false_and,or_false,and_false,
        Finset.mem_insert,Finset.mem_singleton]
      simp only [Fin.ext_iff,b,a,c]
      omega
  refine ⟨.inr b,?_⟩
  rw [← K.card_neighborFinset_eq_degree,nbr]
  simp [hac]

theorem fails_minimum_three [Fintype V] : (flatGadget G s t (padding (Fintype.card V))).minDegree < 3 := by
  let n := Fintype.card V
  have hn : 0<n := Fintype.card_pos_iff.mpr ⟨s⟩
  have hq := (bounds hn).1
  obtain ⟨v,hv⟩ := degree_two G s t (m := padding n) (by unfold padding; omega)
  change (flatGadget G s t (padding n)).minDegree < 3
  have h := (flatGadget G s t (padding n)).minDegree_le_degree v
  omega

end DyadicHamilton

#print axioms DyadicHamilton.polynomial_size
#print axioms DyadicHamilton.fails_minimum_three
