import Splice

/-! A repeatable two-edge extension preserving a four-perfect-matching cover. -/

open SimpleGraph Finset BergeFulkersonConjecture
namespace StarMatching

abbrev K4 := (⊤ : SimpleGraph (Fin 4))

private def partner : Fin 3 → Fin 4 → Fin 4 := ![![1,0,3,2],![2,3,0,1],![3,2,1,0]]

private def block (i : Fin 3) : K4.Subgraph where
  verts := Set.univ
  Adj x y := partner i x=y
  adj_sub := by
    rintro x _ rfl
    exact (by decide : ∀ j a, a≠partner j a) i x
  edge_vert _ := Set.mem_univ _
  symm := ⟨by rintro x _ rfl; exact (by decide : ∀ j a, partner j (partner j a)=a) i x⟩

private theorem block_perfect (i) : (block i).IsPerfectMatching :=
  Subgraph.isPerfectMatching_iff.mpr (fun x => ⟨partner i x,rfl,fun y h => (show partner i x=y from h).symm⟩)

private def fourColors (twice : Bool) : Fin 4 → Fin 3 :=
  if twice then ![0,1,2,0] else ![0,1,2,1]

private theorem block_four (twice : Bool) :
    ∃ F : Fin 4 → K4.Subgraph, (∀ i, (F i).IsPerfectMatching) ∧
    (∀ e∈K4.edgeSet, 0 < multiplicity F e) ∧
    multiplicity F s(0,1)=(if twice then 2 else 1) ∧
    multiplicity F s(2,3)=multiplicity F s(0,1) := by
  classical
  let F i := block (fourColors twice i)
  have count (x y : Fin 4) : multiplicity F s(x,y)=
      (Finset.univ.filter (fun i => partner (fourColors twice i) x=y)).card := by
    rw [multiplicity_mk]
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  refine ⟨F,fun i => block_perfect _,?_,?_,?_⟩
  · intro e he
    induction e using Sym2.inductionOn with | _ x y =>
      rw [count]
      exact (by decide : ∀ t x y, x≠y → 0 < (Finset.univ.filter
        (fun i => partner (fourColors t i) x=y)).card) twice x y he
  · rw [count]
    exact (by decide : ∀ t, (Finset.univ.filter (fun i => partner (fourColors t i) 0=1)).card=
      (if t then 2 else 1)) twice
  · rw [count,count]
    exact (by decide : ∀ t, (Finset.univ.filter (fun i => partner (fourColors t i) 2=3)).card=
      (Finset.univ.filter (fun i => partner (fourColors t i) 0=1)).card) twice

/-- Three color classes of K4, each repeated twice. -/
theorem block_six : ∃ F : Fin 6 → K4.Subgraph, IsPerfectMatchingCover K4 6 2 F := by
  classical
  let j : Fin 6 → Fin 3 := ![0,1,2,0,1,2]
  refine ⟨fun i => block (j i),fun i => block_perfect _,?_⟩
  intro e he
  induction e using Sym2.inductionOn with | _ x y =>
    have h : (Finset.univ.filter (fun i => partner (j i) x=y)).card=2 :=
      (by decide : ∀ u v, u≠v → (Finset.univ.filter (fun i => partner (j i) u=v)).card=2) x y he
    convert h using 1
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rfl

/-- Keep the old edge multiplicities, and carry the marked multiplicity to an
internal edge of the new K4 block so that the extension can be iterated. -/
theorem splice_four_K4 {V : Type} (G : SimpleGraph V) {a b : V} (ab : G.Adj a b)
    {A : Fin 4 → G.Subgraph} (perfect : ∀ i, (A i).IsPerfectMatching)
    (cover : ∀ e∈G.edgeSet, 0 < multiplicity A e)
    (mark : multiplicity A s(a,b)=1 ∨ multiplicity A s(a,b)=2) :
    ∃ M : Fin 4 → (splice G K4 a b 0 1).Subgraph,
      (∀ i, (M i).IsPerfectMatching) ∧
      (∀ e∈(splice G K4 a b 0 1).edgeSet, 0 < multiplicity M e) ∧
      (∀ x y : V, s(x,y)≠s(a,b) → multiplicity M s(Sum.inl x,Sum.inl y)=multiplicity A s(x,y)) ∧
      multiplicity M s(Sum.inr 2,Sum.inr 3)=multiplicity A s(a,b) := by
  let double := decide (multiplicity A s(a,b)=2)
  obtain ⟨F,fpm,fc,markF,next⟩ := block_four double
  have same : multiplicity A s(a,b)=multiplicity F s(0,1) := by
    rw [markF]
    rcases mark with h|h <;> simp [double,h]
  obtain ⟨M,mPM,left,right,cross₁,cross₂⟩ := splice_profile G K4 ab (by decide : K4.Adj 0 1) perfect fpm same
  have first : 0 < multiplicity M s(Sum.inl a,Sum.inr 0) := cross₁ ▸ cover _ ab
  have second : 0 < multiplicity M s(Sum.inl b,Sum.inr 1) := cross₂ ▸ cover _ ab
  refine ⟨M,mPM,?_,left,(right 2 3 (by decide)).trans (next.trans same.symm)⟩
  intro e he
  induction e using Sym2.inductionOn with | _ x y =>
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        obtain ⟨xy,ne⟩ := (show G.Adj x y ∧ s(x,y)≠s(a,b) from he)
        exact left x y ne ▸ cover _ xy
      | inr y =>
        rcases (show True ∧ cross a b 0 1 x y from he).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact first
        · exact second
    | inr x =>
      cases y with
      | inr y =>
        obtain ⟨xy,ne⟩ := (show K4.Adj x y ∧ s(x,y)≠s(0,1) from he)
        exact right x y ne ▸ fc _ xy
      | inl y =>
        rw [Sym2.eq_swap]
        rcases (show True ∧ cross a b 0 1 y x from he).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact first
        · exact second

end StarMatching
#print axioms StarMatching.block_six
#print axioms StarMatching.splice_four_K4
