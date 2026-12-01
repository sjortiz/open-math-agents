import StarMatching
import Mathlib

/-! Gluing uniform perfect matching covers along a two-edge cut. -/

namespace StarMatching
open SimpleGraph BergeFulkersonConjecture

def cross {V W : Type} (a b : V) (c d : W) (x : V) (y : W) : Prop :=
  (x=a ∧ y=c) ∨ (x=b ∧ y=d)

def spliceRel {V W : Type} (L : V → V → Prop) (R : W → W → Prop)
    (on : Prop) (a b : V) (c d : W) : V ⊕ W → V ⊕ W → Prop
  | .inl x,.inl y => L x y ∧ s(x,y) ≠ s(a,b)
  | .inr x,.inr y => R x y ∧ s(x,y) ≠ s(c,d)
  | .inl x,.inr y | .inr y,.inl x => on ∧ cross a b c d x y

private theorem spliceSymm {V W : Type} {L : V → V → Prop} {R : W → W → Prop}
    (hl : ∀ {x y}, L x y → L y x) (hr : ∀ {x y}, R x y → R y x)
    (on : Prop) (a b : V) (c d : W) {u v} (adj : spliceRel L R on a b c d u v) :
    spliceRel L R on a b c d v u := by
  cases u <;> cases v <;> simp only [spliceRel] at *
  · exact ⟨hl adj.1, by simpa only [Sym2.eq_swap] using adj.2⟩
  · exact adj
  · exact adj
  · exact ⟨hr adj.1, by simpa only [Sym2.eq_swap] using adj.2⟩

/-- Remove the indicated edge from each graph, joining corresponding endpoints
with two new edges. -/
def splice {V W : Type} (G : SimpleGraph V) (T : SimpleGraph W) (a b : V) (c d : W) :
    SimpleGraph (V ⊕ W) where
  Adj := spliceRel G.Adj T.Adj True a b c d
  symm := ⟨fun _ _ => spliceSymm (L:=G.Adj) (R:=T.Adj) (fun h => h.symm) (fun h => h.symm) True a b c d⟩
  loopless := ⟨fun x => by cases x <;> intro h <;> exact h.1.ne rfl⟩

private def leftRel {V W : Type} (r : V → V → Prop) (a b : V) (c d : W) (on : Prop) (x : V) :
    V ⊕ W → Prop
  | .inl y => r x y ∧ s(x,y) ≠ s(a,b)
  | .inr y => on ∧ cross a b c d x y

private theorem leftUnique {V W : Type} {r : V → V → Prop} (sym : ∀ {x y}, r x y → r y x)
    (uniq : ∀ x, ∃! w, r x w) {a b : V} (ne : a ≠ b) (c d : W) (on : Prop)
    (agree : on ↔ r a b) (x : V) :
    ∃! z : V ⊕ W, leftRel r a b c d on x z := by
  classical
  obtain ⟨y,hy,unique⟩ := uniq x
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

private theorem spliceMatching_perfect {V W : Type} {G : SimpleGraph V} {T : SimpleGraph W}
    {A : G.Subgraph} {B : T.Subgraph} (ha : A.IsPerfectMatching) (hb : B.IsPerfectMatching)
    {a b : V} {c d : W} (ab : a≠b) (cd : c≠d) (agree : A.Adj a b ↔ B.Adj c d) :
    (spliceMatching A B a b c d).IsPerfectMatching := by
  apply Subgraph.isPerfectMatching_iff.mpr
  rintro (x|x)
  · apply (existsUnique_congr (p:=leftRel A.Adj a b c d (A.Adj a b) x) (fun z => by cases z <;> rfl)).mp
    exact leftUnique (r:=A.Adj) (fun h => h.symm) (Subgraph.isPerfectMatching_iff.mp ha) ab c d _ Iff.rfl x
  · obtain ⟨z,hz,uniq⟩ := leftUnique (r:=B.Adj) (fun h => h.symm) (Subgraph.isPerfectMatching_iff.mp hb) cd a b _ agree x
    have equiv (w : W ⊕ V) : (spliceMatching A B a b c d).Adj (Sum.inr x) w.swap ↔
      leftRel B.Adj c d a b (A.Adj a b) x w := by
      cases w <;> simp [spliceMatching,spliceRel,leftRel,cross,and_comm]
    refine ⟨z.swap,(equiv z).mpr hz,?_⟩
    intro w hw
    have eq := uniq w.swap ((equiv w.swap).mp (by simpa using hw))
    simpa using congrArg Sum.swap eq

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
private theorem adj_count {V : Type} {G : SimpleGraph V} {k m} {A : Fin k → G.Subgraph}
    (cov : IsPerfectMatchingCover G k m A) {x y : V} (xy : G.Adj x y) :
    (Finset.univ.filter (fun i => (A i).Adj x y)).card=m := by
  convert cov.2 s(x,y) xy using 1
  congr 1

open Classical in
private theorem reorder {I : Type} [Fintype I] (π : I ≃ I) (p : I → Prop) :
    (Finset.univ.filter (fun i => p (π i))).card=(Finset.univ.filter p).card := by
  simpa only [Fintype.card_subtype] using Fintype.card_congr (π.subtypeEquiv (p:=fun i=>p (π i)) (q:=p) (fun _=>Iff.rfl))

open Classical in
/-- Number of members of an indexed family that contain an edge. -/
noncomputable def multiplicity {V : Type} {G : SimpleGraph V} {k : ℕ}
    (A : Fin k → G.Subgraph) (e : Sym2 V) : ℕ := (Finset.univ.filter fun i => e∈(A i).edgeSet).card

open Classical in
theorem multiplicity_mk {V : Type} {G : SimpleGraph V} {k : ℕ} (A : Fin k → G.Subgraph) (x y : V) :
    multiplicity A s(x,y)=(Finset.univ.filter (fun i => (A i).Adj x y)).card := by
  unfold multiplicity
  congr 1

/-- Two indexed families of perfect matchings splice provided their marked
edges have the same multiplicity. All other multiplicities are preserved;
both new edges receive the common marked-edge multiplicity. -/
theorem splice_profile {V W : Type} (G : SimpleGraph V) (T : SimpleGraph W)
    {a b : V} {c d : W} (ab : G.Adj a b) (cd : T.Adj c d)
    {k : ℕ} {A : Fin k → G.Subgraph} {B : Fin k → T.Subgraph}
    (hA : ∀ i, (A i).IsPerfectMatching) (hB : ∀ i, (B i).IsPerfectMatching)
    (same : multiplicity A s(a,b)=multiplicity B s(c,d)) :
    ∃ M : Fin k → (splice G T a b c d).Subgraph,
      (∀ i, (M i).IsPerfectMatching) ∧
      (∀ x y : V, s(x,y)≠s(a,b) →
        multiplicity M s(Sum.inl x,Sum.inl y)=multiplicity A s(x,y)) ∧
      (∀ x y : W, s(x,y)≠s(c,d) →
        multiplicity M s(Sum.inr x,Sum.inr y)=multiplicity B s(x,y)) ∧
      multiplicity M s(Sum.inl a,Sum.inr c)=multiplicity A s(a,b) ∧
      multiplicity M s(Sum.inl b,Sum.inr d)=multiplicity A s(a,b) := by
  classical
  simp only [multiplicity_mk] at same ⊢
  obtain ⟨π,agree⟩ := align (fun i => (A i).Adj a b) (fun i => (B i).Adj c d) same
  let M i := spliceMatching (A i) (B (π i)) a b c d
  have count (u v : V ⊕ W) (P : Fin k → Prop) [DecidablePred P]
      (iff : ∀ i, (M i).Adj u v ↔ P i) :
      (Finset.univ.filter (fun i => (M i).Adj u v)).card=(Finset.univ.filter P).card := by
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact iff i
  refine ⟨M,fun i => spliceMatching_perfect (hA i) (hB _) ab.ne cd.ne (agree i),?_,?_,?_,?_⟩
  · intro x y ne
    exact count _ _ _ (fun _ => and_iff_left ne)
  · intro x y ne
    exact (count (Sum.inr x) (Sum.inr y) (fun i => (B (π i)).Adj x y) (fun _ => and_iff_left ne)).trans (reorder π (fun i => (B i).Adj x y))
  · exact count _ _ _ (fun _ => and_iff_left (Or.inl ⟨rfl,rfl⟩))
  · exact count _ _ _ (fun _ => and_iff_left (Or.inr ⟨rfl,rfl⟩))

/-- If each of two graphs has a k-member perfect matching cover of multiplicity m,
so does their two-edge sum. -/
theorem splice_cover {V W : Type} (G : SimpleGraph V) (T : SimpleGraph W)
    {a b : V} {c d : W} (ab : G.Adj a b) (cd : T.Adj c d)
    {k m : ℕ} {A : Fin k → G.Subgraph} {B : Fin k → T.Subgraph}
    (hA : IsPerfectMatchingCover G k m A) (hB : IsPerfectMatchingCover T k m B) :
    ∃ M : Fin k → (splice G T a b c d).Subgraph, IsPerfectMatchingCover _ k m M := by
  classical
  obtain ⟨π,agree⟩ := align (fun i => (A i).Adj a b) (fun i => (B i).Adj c d)
    ((adj_count hA ab).trans (adj_count hB cd).symm)
  let M i := spliceMatching (A i) (B (π i)) a b c d
  refine ⟨M,fun i => spliceMatching_perfect (hA.1 i) (hB.1 (π i)) ab.ne cd.ne (agree i),?_⟩
  intro e
  induction e using Sym2.inductionOn with
  | _ u v =>
    intro adj
    have count (P : Fin k → Prop) [DecidablePred P] (hp : (Finset.univ.filter P).card=m)
        (iff : ∀ i, (M i).Adj u v ↔ P i) :
        (Finset.univ.filter (fun i => s(u,v) ∈ (M i).edgeSet)).card=m := by
      convert hp using 1
      congr 1
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact Subgraph.mem_edgeSet.trans (iff i)
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        obtain ⟨uv,diff⟩ := (show G.Adj u v ∧ s(u,v) ≠ s(a,b) from adj)
        exact count _ (adj_count hA uv) (fun _ => and_iff_left diff)
      | inr v =>
        have cross' := (show True ∧ cross a b c d u v from adj).2
        exact count _ (adj_count hA ab) (fun _ => and_iff_left cross')
    | inr u =>
      cases v with
      | inl v =>
        have cross' := (show True ∧ cross a b c d v u from adj).2
        exact count _ (adj_count hA ab) (fun _ => and_iff_left cross')
      | inr v =>
        obtain ⟨uv,diff⟩ := (show T.Adj u v ∧ s(u,v) ≠ s(c,d) from adj)
        exact count _ ((reorder π (fun i => (B i).Adj u v)).trans (adj_count hB uv))
          (fun _ => and_iff_left diff)

end StarMatching
#print axioms StarMatching.splice_cover
#print axioms StarMatching.splice_profile
