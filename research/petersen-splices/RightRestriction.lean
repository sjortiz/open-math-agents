import SpliceRestriction

/-! Restriction of arbitrary perfect matching covers across an even two-edge cut. -/
open SimpleGraph
namespace StarMatching
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {T : SimpleGraph W} {a b : V} {c d : W}
private def rightMatching (M : (splice G T a b c d).Subgraph) (cd : T.Adj c d) : T.Subgraph where
  verts := Set.univ
  Adj x y := M.Adj (.inr x) (.inr y) ∨ (s(x,y)=s(c,d) ∧ M.Adj (.inl a) (.inr c))
  adj_sub := by
    rintro x y (h|⟨h,_⟩)
    · exact (show T.Adj x y ∧ _ from M.adj_sub h).1
    · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      exacts [cd,cd.symm]
  edge_vert _ := trivial
  symm := ⟨by rintro x y (h|⟨h,used⟩); exact Or.inl h.symm
              exact Or.inr ⟨(Sym2.eq_swap ..).trans h,used⟩⟩

private theorem right_perfect (M : (splice G T a b c d).Subgraph) (cd : T.Adj c d)
    (pm : M.IsPerfectMatching) (even : Even (Fintype.card V)) : (rightMatching M cd).IsPerfectMatching := by
  classical
  let S : Finset (V ⊕ W) := Finset.univ.map Function.Embedding.inl
  have sin (x : V) : Sum.inl x ∈ S := by simp [S]
  have sout (x : W) : Sum.inr x ∉ S := by simp [S]
  have pair : M.Adj (.inl a) (.inr c) ↔ M.Adj (.inl b) (.inr d) := by
    apply matching_two_cut pm S (by simpa [S] using even) (sin a) (sout c) (sin b) (sout d)
    rintro (x|x) hx (y|y) hy edge
    · exact (hy (sin y)).elim
    · rcases (show True ∧ cross a b c d x y from edge).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    all_goals exact (sout x hx).elim
  apply Subgraph.isPerfectMatching_iff.mpr
  intro x
  let project : V ⊕ W → W := Sum.elim (fun _ => if x=c then d else c) id
  have forward {z} (adj : M.Adj (.inr x) z) : (rightMatching M cd).Adj x (project z) := by
    cases z with
    | inr y => exact Or.inl adj
    | inl y =>
      rcases (show True ∧ cross a b c d y x from M.adj_sub adj).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr ⟨by simp [project],adj.symm⟩
      · exact Or.inr ⟨by simp [project,cd.ne.symm,Sym2.eq_swap],pair.mpr adj.symm⟩
  obtain ⟨z,adj,uniq⟩ := Subgraph.isPerfectMatching_iff.mp pm (.inr x)
  refine ⟨project z,forward adj,?_⟩
  rintro y (internal|⟨edge,used⟩)
  · exact congrArg project (uniq (.inr y) internal)
  · rcases Sym2.eq_iff.mp edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [project] using congrArg project (uniq (.inl a) used.symm)
    · simpa [project,cd.ne.symm] using congrArg project (uniq (.inl b) (pair.mp used).symm)

theorem restrict_right_cover {k : ℕ} (F : Fin k → (splice G T a b c d).Subgraph)
    (cd : T.Adj c d) (even : Even (Fintype.card V)) (pm : ∀ i, (F i).IsPerfectMatching)
    (cover : ∀ e ∈ (splice G T a b c d).edgeSet, ∃ i, e ∈ (F i).edgeSet) :
    ∃ H : Fin k → T.Subgraph, (∀ i, (H i).IsPerfectMatching) ∧ ∀ e∈T.edgeSet, ∃ i, e ∈ (H i).edgeSet := by
  refine ⟨fun i => rightMatching (F i) cd,fun i => right_perfect _ cd (pm i) even,?_⟩
  intro e
  induction e using Sym2.inductionOn with | _ x y =>
    intro edge
    by_cases eq : s(x,y)=s(c,d)
    · obtain ⟨i,h⟩ := cover s(Sum.inl a,Sum.inr c) (show (splice G T a b c d).Adj (.inl a) (.inr c) from ⟨trivial,Or.inl ⟨rfl,rfl⟩⟩)
      exact ⟨i,Or.inr ⟨eq,h⟩⟩
    · obtain ⟨i,h⟩ := cover s(Sum.inr x,Sum.inr y) (show (splice G T a b c d).Adj (.inr x) (.inr y) from ⟨edge,eq⟩)
      exact ⟨i,Or.inl h⟩

end StarMatching
#print axioms StarMatching.restrict_right_cover
