import Splice
import CutParity
import PetBase

/-! Petersen colorings on an edge sum restrict to each closed side. -/

open SimpleGraph
namespace StarMatching

/-- An edge map agrees with a star-bijective coloring after identifying each
of its source stars with a star in the colored graph. -/
private theorem transfer {V X W : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : SimpleGraph X} [DecidableRel K.Adj] {T : SimpleGraph W} [DecidableRel T.Adj]
    {φ : Sym2 X → Sym2 W} (color : StarMap K T φ) (ι : V → X) (ψ : Sym2 V → Sym2 W)
    (lift : V → Sym2 V → Sym2 X)
    (image : ∀ x, (G.incidenceFinset x).image (lift x)=K.incidenceFinset (ι x))
    (inject : ∀ x, Set.InjOn (lift x) (G.incidenceFinset x : Set (Sym2 V)))
    (agree : ∀ x e, e∈G.incidenceFinset x → ψ e=φ (lift x e)) : StarMap G T ψ := by
  intro x
  obtain ⟨w,star,inj⟩ := color (ι x)
  have lands e (h : e∈G.incidenceFinset x) : lift x e ∈ K.incidenceFinset (ι x) :=
    image x ▸ Finset.mem_image_of_mem _ h
  refine ⟨w,?_,?_⟩
  · rw [←star,←image,Finset.image_image]
    exact Finset.image_congr (fun e he => agree x e he)
  · intro a ha b hb eq
    apply inject x ha hb
    apply inj (lands a ha) (lands b hb)
    exact (agree x _ ha).symm.trans (eq.trans (agree x _ hb))

private theorem left_stars {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : SimpleGraph W) (a b : V) (c d : W)
    (ab : G.Adj a b) [DecidableRel (splice G T a b c d).Adj] (x : V) :
    ∃ lift : Sym2 V → Sym2 (V ⊕ W),
      (G.incidenceFinset x).image lift = (splice G T a b c d).incidenceFinset (.inl x) ∧
      Set.InjOn lift (G.incidenceFinset x : Set (Sym2 V)) ∧
      ∀ e, lift e = if e=s(a,b) then (if x=b then s(Sum.inl b,Sum.inr d) else s(Sum.inl a,Sum.inr c))
        else e.map Sum.inl := by
  classical
  let lift (e : Sym2 V) : Sym2 (V ⊕ W) := if e=s(a,b) then
    (if x=b then s(Sum.inl b,Sum.inr d) else s(Sum.inl a,Sum.inr c)) else e.map Sum.inl
  let K := splice G T a b c d
  have hab := ab.ne
  have member {e : Sym2 V} (he : e ∈ G.incidenceFinset x) :
      ∃ y, e=s(x,y) ∧ G.Adj x y := by
    have hh := (G.mem_incidenceFinset _ _).mp he
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hh.2
    exact ⟨y,rfl,G.mk'_mem_incidenceSet_left_iff.mp hh⟩
  have memK {z : V ⊕ W} : s(Sum.inl x,z) ∈ K.incidenceFinset (Sum.inl x) ↔ K.Adj (Sum.inl x) z :=
    (K.mem_incidenceFinset ..).trans K.mk'_mem_incidenceSet_left_iff
  have memG {y : V} : s(x,y) ∈ G.incidenceFinset x ↔ G.Adj x y :=
    (G.mem_incidenceFinset ..).trans G.mk'_mem_incidenceSet_left_iff
  refine ⟨lift,?_,?_,fun _ => rfl⟩
  · apply Finset.ext
    intro f
    constructor
    · intro hf
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨y,rfl,edge⟩ := member he
      by_cases eq : s(x,y)=s(a,b)
      · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · simp only [lift,if_pos rfl,if_neg hab]
          exact memK.mpr ⟨trivial,Or.inl ⟨rfl,rfl⟩⟩
        · simp only [lift,if_pos eq]
          exact memK.mpr ⟨trivial,Or.inr ⟨rfl,rfl⟩⟩
      · simp only [lift,if_neg eq,Sym2.map_mk]
        exact memK.mpr ⟨edge,eq⟩
    · intro hf
      have hh := (K.mem_incidenceFinset ..).mp hf
      obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hh.2
      have ed := K.mk'_mem_incidenceSet_left_iff.mp hh
      cases z with
      | inl y =>
        obtain ⟨xy,ne⟩ := (show G.Adj x y ∧ s(x,y)≠s(a,b) from ed)
        exact Finset.mem_image.mpr ⟨s(x,y),memG.mpr xy,by simp [lift,ne]⟩
      | inr y =>
        rcases (show True ∧ cross a b c d x y from ed).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Finset.mem_image.mpr ⟨s(x,b),memG.mpr ab,by simp [lift,hab]⟩
        · exact Finset.mem_image.mpr ⟨s(x,a),memG.mpr ab.symm,by simp [lift,Sym2.eq_swap]⟩
  · intro e he f hf eq
    obtain ⟨y,rfl,_⟩ := member he
    obtain ⟨z,rfl,_⟩ := member hf
    by_cases ey : s(x,y)=s(a,b) <;> by_cases ez : s(x,z)=s(a,b)
    · exact ey.trans ez.symm
    · simp only [lift,if_pos ey,if_neg ez,Sym2.map_mk] at eq
      split at eq <;> rcases Sym2.eq_iff.mp eq with h|h <;> simp_all
    · simp only [lift,if_neg ey,if_pos ez,Sym2.map_mk] at eq
      split at eq <;> rcases Sym2.eq_iff.mp eq with h|h <;> simp_all
    · simp only [lift,if_neg ey,if_neg ez,Sym2.map_mk] at eq
      exact congrArg (fun w => s(x,w)) (Sum.inl.inj (Sym2.congr_right.mp eq))

/-- Across a two-edge sum, a Petersen coloring restricts to the first graph
after putting back its removed edge. -/
theorem restrict_petersen {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : SimpleGraph W) (a b : V) (c d : W)
    (even : Even (Fintype.card V)) (ab : G.Adj a b)
    [DecidableRel (splice G T a b c d).Adj] {φ : Sym2 (V ⊕ W) → Sym2 PetersenVertex}
    (color : StarMap (splice G T a b c d) petersenGraph φ) :
    ∃ ψ, StarMap G petersenGraph ψ := by
  classical
  let S : Finset (V ⊕ W) := Finset.univ.map Function.Embedding.inl
  let K := splice G T a b c d
  have sin (x : V) : Sum.inl x ∈ S := by simp [S]
  have sout (x : W) : Sum.inr x ∉ S := by simp [S]
  have card : Even S.card := by simpa [S] using even
  have pair : φ s(Sum.inl a,Sum.inr c)=φ s(Sum.inl b,Sum.inr d) := by
    apply maps_two_cut color PetersenBaseCertificate.separates S card (sin a) (sout c) (sin b) (sout d)
    · exact ⟨trivial,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨trivial,Or.inr ⟨rfl,rfl⟩⟩
    · rintro (x|x) hx (y|y) hy edge
      · exact (hy (sin y)).elim
      · rcases (show True ∧ cross a b c d x y from edge).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
      · exact (sout x hx).elim
      · exact (sout x hx).elim
  choose lift image inject formula using left_stars G T a b c d ab
  let ψ (e : Sym2 V) := if e=s(a,b) then φ s(Sum.inl a,Sum.inr c) else φ (e.map Sum.inl)
  refine ⟨ψ,transfer color Sum.inl ψ lift image inject ?_⟩
  intro x e _
  rw [formula]
  by_cases cut : e=s(a,b)
  · by_cases xb : x=b <;> simp [ψ,cut,xb,pair]
  · simp [ψ,cut]

end StarMatching
#print axioms StarMatching.restrict_petersen
