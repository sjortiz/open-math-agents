import FourSixFamily
import FourConsequences

/-! A one-vertex defect survives a two-edge splice away from that vertex.
The local splice construction and its index alignment adapt StarMatching.Splice. -/
namespace OneTriangle
open SimpleGraph Finset StarMatching BergeFulkersonConjecture
open scoped Classical

def OneDefect {V : Type} (G : SimpleGraph V) (z : V) (F : Fin 4 → G.Subgraph) : Prop :=
  (∀ i, (F i).verts = Set.univ) ∧
  (∀ i x, i ≠ 0 ∨ x ≠ z → ∃! y, (F i).Adj x y) ∧
  (∀ y, G.Adj z y → (F 0).Adj z y) ∧
  ∀ e ∈ G.edgeSet, multiplicity F e = 1 ∨ multiplicity F e = 2

private theorem spliceSymm {V W : Type} {L : V → V → Prop} {R : W → W → Prop}
    (hl : ∀ {x y}, L x y → L y x) (hr : ∀ {x y}, R x y → R y x)
    (on : Prop) (a b : V) (c d : W) {u v} (adj : spliceRel L R on a b c d u v) :
    spliceRel L R on a b c d v u := by
  cases u <;> cases v <;> simp only [spliceRel] at *
  · exact ⟨hl adj.1, by simpa only [Sym2.eq_swap] using adj.2⟩
  · exact adj
  · exact adj
  · exact ⟨hr adj.1, by simpa only [Sym2.eq_swap] using adj.2⟩

private def leftRel {V W : Type} (r : V → V → Prop) (a b : V) (c d : W) (on : Prop) (x : V) :
    V ⊕ W → Prop
  | .inl y => r x y ∧ s(x,y) ≠ s(a,b)
  | .inr y => on ∧ cross a b c d x y

private theorem leftUnique {V W : Type} {r : V → V → Prop} (sym : ∀ {x y}, r x y → r y x)
    {a b : V} (ne : a ≠ b) (c d : W) (on : Prop)
    (agree : on ↔ r a b) (x : V) (uniq : ∃! w, r x w) :
    ∃! z : V ⊕ W, leftRel r a b c d on x z := by
  classical
  obtain ⟨y,hy,unique⟩ := uniq
  by_cases same : s(x,y)=s(a,b)
  · rcases Sym2.eq_iff.mp same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨.inr c,⟨agree.mpr hy,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
      rintro (w|w) h
      · exact (h.2 (by rw [unique w h.1])).elim
      · exact congrArg Sum.inr (h.2.elim (fun e => e.2) (fun e => (ne e.1).elim))
    · refine ⟨.inr d,⟨agree.mpr (sym hy),Or.inr ⟨rfl,rfl⟩⟩,?_⟩
      rintro (w|w) h
      · exact (h.2 (by rw [unique w h.1,Sym2.eq_swap])).elim
      · exact congrArg Sum.inr (h.2.elim (fun e => (ne e.1.symm).elim) (fun e => e.2))
  · refine ⟨.inl y,⟨hy,same⟩,?_⟩
    rintro (w|w) h
    · exact congrArg Sum.inl (unique w h.1)
    · have edge := agree.mp h.1
      rcases h.2 with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact (same (by rw [←unique b edge])).elim
      · exact (same (by rw [←unique a (sym edge),Sym2.eq_swap])).elim

private def spliceMatching {V W : Type} {G : SimpleGraph V} {T : SimpleGraph W}
    (A : G.Subgraph) (B : T.Subgraph) (a b : V) (c d : W) : (splice G T a b c d).Subgraph where
  verts := Set.univ
  Adj := spliceRel A.Adj B.Adj (A.Adj a b) a b c d
  adj_sub := by
    rintro (x|x) (y|y) h
    · exact ⟨A.adj_sub h.1,h.2⟩
    · exact ⟨trivial,h.2⟩
    · exact ⟨trivial,h.2⟩
    · exact ⟨B.adj_sub h.1,h.2⟩
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ => spliceSymm (L:=A.Adj) (R:=B.Adj) (fun h => h.symm) (fun h => h.symm) _ a b c d⟩

private theorem align {I : Type} [Fintype I] (P Q : I → Prop) [DecidablePred P] [DecidablePred Q]
    (eq : (Finset.univ.filter P).card=(Finset.univ.filter Q).card) :
    ∃ perm : I ≃ I, ∀ i, P i ↔ Q (perm i) := by
  classical
  have sz : Fintype.card {i // P i}=Fintype.card {i // Q i} := by simpa only [Fintype.card_subtype] using eq
  let left := Fintype.equivOfCardEq sz
  let right := Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl P Q sz)
  let perm := (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr left right).trans (Equiv.sumCompl Q))
  refine ⟨perm,fun i => ?_⟩
  by_cases hi : P i
  · simp only [perm,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos hi,
      Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCompl_apply_inl]
    exact iff_of_true hi (left ⟨i,hi⟩).property
  · simp only [perm,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg hi,
      Equiv.sumCongr_apply,Sum.map_inr,Equiv.sumCompl_apply_inr]
    exact iff_of_false hi (right ⟨i,hi⟩).property

open Classical in
private theorem reorder {I : Type} [Fintype I] (π : I ≃ I) (p : I → Prop) :
    (Finset.univ.filter (fun i => p (π i))).card=(Finset.univ.filter p).card := by
  simpa only [Fintype.card_subtype] using Fintype.card_congr (π.subtypeEquiv (p:=fun i=>p (π i)) (q:=p) (fun _=>Iff.rfl))

theorem splice_one_defect {V W : Type} (G : SimpleGraph V) (T : SimpleGraph W)
    {a b : V} {c d z : W} (ab : G.Adj a b) (cd : T.Adj c d) (zc : z ≠ c) (zd : z ≠ d)
    {A : Fin 4 → G.Subgraph} {B : Fin 4 → T.Subgraph} (pm : ∀ i, (A i).IsPerfectMatching)
    (cover : ∀ e ∈ G.edgeSet, multiplicity A e = 1 ∨ multiplicity A e = 2)
    (defect : OneDefect T z B) (same : multiplicity A s(a,b) = multiplicity B s(c,d)) :
    ∃ F : Fin 4 → (splice G T a b c d).Subgraph, OneDefect _ (.inr z) F := by
  classical
  obtain ⟨_,regular,exception,rightCover⟩ := defect
  have eq := same.symm
  simp only [multiplicity_mk] at eq
  obtain ⟨π,link⟩ := align (fun i => (B i).Adj c d) (fun i => (A i).Adj a b) eq
  let F i := spliceMatching (A (π i)) (B i) a b c d
  have count (u v : V ⊕ W) (P : Fin 4 → Prop) [DecidablePred P]
      (iff : ∀ i, (F i).Adj u v ↔ P i) :
      multiplicity F s(u,v) = (univ.filter P).card := by
    rw [multiplicity_mk]
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact iff i
  refine ⟨F,(fun _ => rfl),?_,?_,?_⟩
  · intro i x good
    cases x with
    | inl x =>
      apply (existsUnique_congr (p:=leftRel (A (π i)).Adj a b c d ((A (π i)).Adj a b) x)
        (fun w => by cases w <;> rfl)).mp
      exact leftUnique (r:=(A (π i)).Adj) (fun h => h.symm) ab.ne c d _ Iff.rfl x
        (Subgraph.isPerfectMatching_iff.mp (pm (π i)) x)
    | inr x =>
      have hx := regular i x (good.imp_right (fun h e => h (congrArg Sum.inr e)))
      obtain ⟨w,hw,unique⟩ := leftUnique (r:=(B i).Adj) (fun h => h.symm) cd.ne a b _ (link i).symm x hx
      have swap (s : W ⊕ V) : (F i).Adj (.inr x) s.swap ↔
          leftRel (B i).Adj c d a b ((A (π i)).Adj a b) x s := by
        cases s <;> simp [F,spliceMatching,spliceRel,leftRel,cross,and_comm]
      refine ⟨w.swap,(swap w).mpr hw,?_⟩
      intro v hv
      have e := unique v.swap ((swap v.swap).mp (by simpa using hv))
      simpa using congrArg Sum.swap e
  · rintro (v|w) h
    · exact (h.2.elim (fun e => zc e.2) (fun e => zd e.2)).elim
    · exact ⟨exception w h.1,h.2⟩
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have lcount (x y : V) (P : Fin 4 → Prop) [DecidablePred P]
          (hc : ∀ i, P i ↔ (A (π i)).Adj x y) :
          (univ.filter P).card = multiplicity A s(x,y) := by
        rw [multiplicity_mk, ← reorder π (fun i => (A i).Adj x y)]
        congr 1
        ext i
        simp [hc]
      rcases u with x|x <;> rcases v with y|y
      · have h : G.Adj x y ∧ s(x,y) ≠ s(a,b) := he
        rw [count (.inl x) (.inl y) (fun i => (A (π i)).Adj x y) (fun _ => and_iff_left h.2),lcount x y _ (fun _ => Iff.rfl)]
        exact cover _ h.1
      · have h : cross a b c d x y := he.2
        rw [count (.inl x) (.inr y) (fun i => (A (π i)).Adj a b) (fun _ => and_iff_left h),lcount a b _ (fun _ => Iff.rfl)]
        exact cover _ ab
      · have h : cross a b c d y x := he.2
        rw [count (.inr x) (.inl y) (fun i => (A (π i)).Adj a b) (fun _ => and_iff_left h),lcount a b _ (fun _ => Iff.rfl)]
        exact cover _ ab
      · have h : T.Adj x y ∧ s(x,y) ≠ s(c,d) := he
        rw [count (.inr x) (.inr y) (fun i => (B i).Adj x y) (fun _ => and_iff_left h.2),← multiplicity_mk]
        exact rightCover _ h.1

end OneTriangle
#print axioms OneTriangle.splice_one_defect
