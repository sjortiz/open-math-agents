import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2

/-! A graph formulation of the A1/A2/A5 necessary condition of Bright, Cheung,
Stevens, Roy, Kotsireas and Ganesh, "A SAT-based Resolution of Lam's Problem",
§2.3. The registered support profile follows @avivorly and @Baelfur.
Rows with one interior point are absent from the graph. -/
namespace PlaneTen.A5

open Finset
open scoped Classical
abbrev Point := Fin 111
abbrev Row := Fin 6 ⊕ Fin 37
abbrev Interior := Fin 19
abbrev Supports := Row → Finset Interior

def heavy (B : Finset Row) := (univ.filter fun a : Fin 6 => Sum.inl a ∈ B).card
def medium (B : Finset Row) := (univ.filter fun b : Fin 37 => Sum.inr b ∈ B).card

/-- Interior blocks record the six heavy lines and the 37 medium lines. -/
def InteriorDesign (A : Supports) : Prop :=
  (∀ a : Fin 6, (A (.inl a)).card = 5) ∧
  (∀ b : Fin 37, (A (.inr b)).card = 3) ∧
  ∀ p q : Interior, p ≠ q → ∃! r : Row, p ∈ A r ∧ q ∈ A r

/-- The graph joins disjoint interior supports. Its edges are partitioned by
92 cliques: heavy-heavy pairs, heavy-medium-medium triples and medium 4-cliques. -/
def ExteriorPartition (A : Supports) (blocks : Finset (Finset Row)) : Prop :=
  blocks.card = 92 ∧
  (∀ a : Fin 6, (blocks.filter fun B => Sum.inl a ∈ B).card = 6) ∧
  (∀ b : Fin 37, (blocks.filter fun B => Sum.inr b ∈ B).card = 8) ∧
  (∀ B ∈ blocks, (heavy B = 2 ∧ medium B = 0) ∨
    (heavy B = 1 ∧ medium B = 2) ∨ (heavy B = 0 ∧ medium B = 4)) ∧
  (∀ B ∈ blocks, ∀ r ∈ B, ∀ s ∈ B, r ≠ s → Disjoint (A r) (A s)) ∧
  ∀ r s : Row, r ≠ s → Disjoint (A r) (A s) →
    ∃! B : Finset Row, B ∈ blocks ∧ r ∈ B ∧ s ∈ B

private theorem count_relabel {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (T : Finset X) (e : Fin n ≃ ↥T) (f : X → Prop) [DecidablePred f] :
    (univ.filter (fun i => f (e i).val)).card = (T.filter f).card := by
  let g := fun i => (e i).val
  have inj : Function.Injective g := Subtype.val_injective.comp e.injective
  have same : (univ.filter (fun i => f (g i))).image g = T.filter f := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨(e i).property,(mem_filter.mp hi).2⟩
    · intro hx
      obtain ⟨xt,fx⟩ := mem_filter.mp hx
      obtain ⟨i,he⟩ := e.surjective ⟨x,xt⟩
      have eq : g i = x := congrArg Subtype.val he
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,eq ▸ fx⟩,eq⟩
  rw [← same,card_image_of_injective _ inj]

abbrev sec (I : Point → Point → Bool) (S : Finset Point) (l : Point) :=
  (S.filter fun p => I l p = true).card
abbrev pencil (I : Point → Point → Bool) (S : Finset Point) (p : Point) (j : ℕ) :=
  (univ.filter fun l => sec I S l = j ∧ I l p = true).card

theorem graph_of_profile (I : Point → Point → Bool) (S : Finset Point)
    (rowSize : ∀ l, (univ.filter fun p => I l p = true).card = 11)
    (rowPair : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true)
    (colPair : ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true)
    (size : S.card = 19) (types : ∀ l, sec I S l = 1 ∨ sec I S l = 3 ∨ sec I S l = 5)
    (n3 : (univ.filter fun l => sec I S l = 3).card = 37)
    (n5 : (univ.filter fun l => sec I S l = 5).card = 6)
    (outside : ∀ p, p ∉ S → pencil I S p 3 + 2*pencil I S p 5 = 4) :
    ∃ A : Supports, ∃ blocks : Finset (Finset Row), InteriorDesign A ∧ ExteriorPartition A blocks := by
  let H := univ.filter fun l => sec I S l = 5
  let M := univ.filter fun l => sec I S l = 3
  let he : Fin 6 ≃ ↥H := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact n5)).symm
  let me : Fin 37 ≃ ↥M := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact n3)).symm
  let pts : Interior ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  let line : Row → Point := Sum.elim (fun a => (he a).val) (fun b => (me b).val)
  have hi (a : Fin 6) : sec I S (line (.inl a)) = 5 := (mem_filter.mp (he a).property).2
  have mi (b : Fin 37) : sec I S (line (.inr b)) = 3 := (mem_filter.mp (me b).property).2
  have linj : Function.Injective line := by
    intro x y eq
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg Sum.inl (he.injective (Subtype.ext eq))
    · have h := hi x; rw [eq,mi] at h; contradiction
    · have h := mi x; rw [eq,hi] at h; contradiction
    · exact congrArg Sum.inr (me.injective (Subtype.ext eq))
  let A : Supports := fun r => univ.filter fun p => I (line r) (pts p).val = true
  have memA (p r) : p ∈ A r ↔ I (line r) (pts p).val = true := by simp [A]
  have cardA (r) : (A r).card = sec I S (line r) :=
    count_relabel S pts (fun p => I (line r) p = true)
  let B (p : Point) : Finset Row := univ.filter fun r => I (line r) p = true
  have memB (p r) : r ∈ B p ↔ I (line r) p = true := by simp [B]
  have bH (p) : heavy (B p) = pencil I S p 5 := by
    unfold heavy
    simp only [memB]
    change (univ.filter fun a : Fin 6 => I (he a).val p = true).card = _
    rw [count_relabel H he (fun l => I l p = true)]
    simp [H,filter_filter]
  have bM (p) : medium (B p) = pencil I S p 3 := by
    unfold medium
    simp only [memB]
    change (univ.filter fun a : Fin 37 => I (me a).val p = true).card = _
    rw [count_relabel M me (fun l => I l p = true)]
    simp [M,filter_filter]
  have split (p) (hp : p ∉ S) : (heavy (B p) = 2 ∧ medium (B p) = 0) ∨
      (heavy (B p) = 1 ∧ medium (B p) = 2) ∨ (heavy (B p) = 0 ∧ medium (B p) = 4) := by
    rw [bH,bM]
    have bound := outside p hp
    omega
  have two (p) (hp : p ∉ S) : 1 < (B p).card := by
    have hc : (B p).card = heavy (B p) + medium (B p) := by
      change (univ.filter (fun r => I (line r) p = true)).card = _
      calc
        _ = ∑ r : Row, (if I (line r) p = true then 1 else 0 : ℕ) := by
          rw [← sum_filter]; simp
        _ = _ := by
          rw [Fintype.sum_sum_type]
          simp [heavy,medium,memB]
    rcases split p hp with h | h | h <;> omega
  have equalPoint (p q : Point) {r s : Row} (ne : r ≠ s) (hr : r ∈ B p) (hs : s ∈ B p)
      (hr' : r ∈ B q) (hs' : s ∈ B q) : p = q := by
    obtain ⟨_,_,only⟩ := rowPair (line r) (line s) (linj.ne ne)
    exact (only p ⟨(memB _ _).mp hr,(memB _ _).mp hs⟩).trans
      (only q ⟨(memB _ _).mp hr',(memB _ _).mp hs'⟩).symm
  have bInj : Set.InjOn B (↑Sᶜ : Set Point) := by
    intro p hp q _ eq
    obtain ⟨r,hr,s,hs,ne⟩ := one_lt_card.mp (two p (mem_compl.mp hp))
    exact equalPoint p q ne hr hs (eq ▸ hr) (eq ▸ hs)
  have exteriorCount (r : Row) :
      ((Sᶜ.image B).filter fun K => r ∈ K).card + (A r).card = 11 := by
    have setEq : ((Sᶜ.image B).filter fun K => r ∈ K) =
        (Sᶜ.filter fun p => I (line r) p = true).image B := by
      ext K
      simp only [mem_filter,mem_image,mem_compl]
      constructor
      · rintro ⟨⟨p,hp,rfl⟩,hr⟩
        exact ⟨p,⟨hp,(memB p r).mp hr⟩,rfl⟩
      · rintro ⟨p,⟨hp,hr⟩,rfl⟩
        exact ⟨⟨p,hp,rfl⟩,(memB p r).mpr hr⟩
    rw [setEq,card_image_of_injOn (bInj.mono (filter_subset _ _)),cardA]
    change (Sᶜ.filter _).card + (S.filter _).card = 11
    have dis : Disjoint (Sᶜ.filter (fun p => I (line r) p = true)) (S.filter (fun p => I (line r) p = true)) :=
      disjoint_left.mpr fun p hc hs => mem_compl.mp (mem_filter.mp hc).1 (mem_filter.mp hs).1
    rw [← card_union_of_disjoint dis, ← filter_union, show Sᶜ ∪ S = univ by ext p; by_cases hp : p ∈ S <;> simp [hp], rowSize]
  refine ⟨A,Sᶜ.image B,⟨fun a => (cardA _).trans (hi a),fun b => (cardA _).trans (mi b),?_⟩,
    ⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro p q ne
    have pn : (pts p).val ≠ (pts q).val := (Subtype.val_injective.comp pts.injective).ne ne
    obtain ⟨r,⟨rp,rq⟩,uniq⟩ := colPair _ _ pn
    have size2 : 1 < sec I S r := one_lt_card.mpr ⟨_,mem_filter.mpr ⟨(pts p).property,rp⟩,
      _,mem_filter.mpr ⟨(pts q).property,rq⟩,pn⟩
    have lift : ∃ s, line s = r := by
      rcases types r with h | h | h
      · omega
      · obtain ⟨b,eq⟩ := me.surjective ⟨r,mem_filter.mpr ⟨mem_univ _,h⟩⟩
        exact ⟨.inr b,congrArg Subtype.val eq⟩
      · obtain ⟨a,eq⟩ := he.surjective ⟨r,mem_filter.mpr ⟨mem_univ _,h⟩⟩
        exact ⟨.inl a,congrArg Subtype.val eq⟩
    obtain ⟨s,heq⟩ := lift
    refine ⟨s,⟨(memA _ _).mpr (heq ▸ rp),(memA _ _).mpr (heq ▸ rq)⟩,?_⟩
    intro t ht
    exact linj ((uniq (line t) ⟨(memA _ _).mp ht.1,(memA _ _).mp ht.2⟩).trans heq.symm)
  · rw [card_image_of_injOn bInj,card_compl,Fintype.card_fin,size]
  · intro a
    have c := exteriorCount (.inl a)
    rw [cardA,hi] at c
    omega
  · intro b
    have c := exteriorCount (.inr b)
    rw [cardA,mi] at c
    omega
  · intro K hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    exact split p (mem_compl.mp hp)
  · intro K hk r hr s hs ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    apply disjoint_left.mpr
    intro i ri si
    have eq := equalPoint p (pts i).val ne hr hs
      ((memB _ _).mpr ((memA _ _).mp ri)) ((memB _ _).mpr ((memA _ _).mp si))
    exact (mem_compl.mp hp) (eq ▸ (pts i).property)
  · intro r s ne dis
    obtain ⟨p,hp,_⟩ := rowPair (line r) (line s) (linj.ne ne)
    have out : p ∉ S := by
      intro pin
      obtain ⟨i,eq⟩ := pts.surjective ⟨p,pin⟩
      have e : (pts i).val = p := congrArg Subtype.val eq
      exact disjoint_left.mp dis ((memA _ _).mpr (e ▸ hp.1)) ((memA _ _).mpr (e ▸ hp.2))
    have rp := (memB _ _).mpr hp.1
    have sp := (memB _ _).mpr hp.2
    refine ⟨B p,⟨mem_image.mpr ⟨p,mem_compl.mpr out,rfl⟩,rp,sp⟩,?_⟩
    rintro K ⟨hk,hr,hs⟩
    obtain ⟨q,_,rfl⟩ := mem_image.mp hk
    exact congrArg B (equalPoint q p ne hr hs rp sp)

#print axioms graph_of_profile
end PlaneTen.A5
