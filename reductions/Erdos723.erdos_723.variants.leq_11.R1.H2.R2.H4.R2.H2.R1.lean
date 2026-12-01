import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases

/-! A graph formulation of the A1/A2/A5 necessary condition of Bright, Cheung,
Stevens, Roy, Kotsireas and Ganesh, "A SAT-based Resolution of Lam's Problem",
§2.3. The registered support profile follows @avivorly and @Baelfur.
Rows with one interior point are absent from the graph. -/
namespace PlaneTen.A5

open Finset
open scoped Classical
private abbrev Point := Fin 111
private abbrev Row := Fin 6 ⊕ Fin 37
private abbrev Interior := Fin 19
private abbrev Supports := Row → Finset Interior

private def heavy (B : Finset Row) := (univ.filter fun a : Fin 6 => Sum.inl a ∈ B).card
private def medium (B : Finset Row) := (univ.filter fun b : Fin 37 => Sum.inr b ∈ B).card

/-- Interior blocks record the six heavy lines and the 37 medium lines. -/
private def InteriorDesign (A : Supports) : Prop :=
  (∀ a : Fin 6, (A (.inl a)).card = 5) ∧
  (∀ b : Fin 37, (A (.inr b)).card = 3) ∧
  ∀ p q : Interior, p ≠ q → ∃! r : Row, p ∈ A r ∧ q ∈ A r

/-- The graph joins disjoint interior supports. Its edges are partitioned by
92 cliques: heavy-heavy pairs, heavy-medium-medium triples and medium 4-cliques. -/
private def ExteriorPartition (A : Supports) (blocks : Finset (Finset Row)) : Prop :=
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

private abbrev sec (I : Point → Point → Bool) (S : Finset Point) (l : Point) :=
  (S.filter fun p => I l p = true).card
private abbrev pencil (I : Point → Point → Bool) (S : Finset Point) (p : Point) (j : ℕ) :=
  (univ.filter fun l => sec I S l = j ∧ I l p = true).card

private abbrev Family := Fin 68 → Interior × Finset (Finset Row)
private abbrev RowCoordinates := Row ⊕ Fin 68
private abbrev PointCoordinates (blocks : Finset (Finset Row)) := Interior ⊕ ↥blocks

/-- A light line is encoded by one inside center and ten exterior block names. -/
private def evaluate (A : Supports) {blocks : Finset (Finset Row)} (L : Family) :
    RowCoordinates → PointCoordinates blocks → Bool
  | .inl r, .inl i => decide (i ∈ A r)
  | .inl r, .inr B => decide (r ∈ B.val)
  | .inr c, .inl i => decide (i = (L c).1)
  | .inr c, .inr B => decide (B.val ∈ (L c).2)

private def TenSets (blocks : Finset (Finset Row)) (L : Family) : Prop :=
  ∀ c, (L c).2 ⊆ blocks ∧ (L c).2.card = 10

private def InteriorLabels {blocks : Finset (Finset Row)} (pt : PointCoordinates blocks ≃ Point) :
    Finset Point := univ.image (fun i : Interior => pt (.inl i))

private def rowMatrix {blocks : Finset (Finset Row)} (A : Supports) (L : Family)
    (rows : RowCoordinates ≃ Point) (pts : PointCoordinates blocks ≃ Point) :
    Point → Point → Bool := fun r p => evaluate A L (rows.symm r) (pts.symm p)

/-- The two bijections are coordinate identifications; each of the 12,321 matrix
entries is determined by the 43 interior supports, the exterior cliques and the
68 centered ten-sets. -/
private def Encodes (A : Supports) (blocks : Finset (Finset Row)) (I : Point → Point → Bool)
    (S : Finset Point) : Prop := ∃ (L : Family) (rows : RowCoordinates ≃ Point)
      (pts : PointCoordinates blocks ≃ Point),
      TenSets blocks L ∧ I = rowMatrix A L rows pts ∧ S = InteriorLabels pts

theorem encode_profile (I : Point → Point → Bool) (S : Finset Point)
    (rowSize : ∀ l, (univ.filter fun p => I l p = true).card = 11)
    (rowPair : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true)
    (colPair : ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true)
    (size : S.card = 19) (types : ∀ l, sec I S l = 1 ∨ sec I S l = 3 ∨ sec I S l = 5)
    (n1 : (univ.filter fun l => sec I S l = 1).card = 68)
    (n3 : (univ.filter fun l => sec I S l = 3).card = 37)
    (n5 : (univ.filter fun l => sec I S l = 5).card = 6)
    (outside : ∀ p, p ∉ S → pencil I S p 3 + 2*pencil I S p 5 = 4) :
    ∃ A : Supports, ∃ blocks : Finset (Finset Row), InteriorDesign A ∧ ExteriorPartition A blocks ∧ Encodes A blocks I S := by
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
  have coordinates : Encodes A (Sᶜ.image B) I S := by
    let Light := univ.filter (fun l => sec I S l = 1)
    let le : Fin 68 ≃ ↥Light := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact n1)).symm
    let light (c : Fin 68) := (le c).val
    have lsize (c) : sec I S (light c) = 1 := (mem_filter.mp (le c).property).2
    let back : RowCoordinates → Point := Sum.elim line light
    have binj : Function.Injective back := by
      intro x y eq
      rcases x with (a|b)|c <;> rcases y with (d|e)|f
      · exact congrArg Sum.inl (linj eq)
      · exact congrArg Sum.inl (linj eq)
      · have h := hi a; change line (.inl a) = light f at eq; rw [eq,lsize] at h; contradiction
      · exact congrArg Sum.inl (linj eq)
      · exact congrArg Sum.inl (linj eq)
      · have h := mi b; change line (.inr b) = light f at eq; rw [eq,lsize] at h; contradiction
      · have h := lsize c; change light c = line (.inl d) at eq; rw [eq,hi] at h; contradiction
      · have h := lsize c; change light c = line (.inr e) at eq; rw [eq,mi] at h; contradiction
      · exact congrArg Sum.inr (le.injective (Subtype.ext eq))
    have bonto : Function.Surjective back := by
      intro l
      rcases types l with h|h|h
      · obtain ⟨c,e⟩ := le.surjective ⟨l,mem_filter.mpr ⟨mem_univ _,h⟩⟩
        exact ⟨.inr c,congrArg Subtype.val e⟩
      · obtain ⟨c,e⟩ := me.surjective ⟨l,mem_filter.mpr ⟨mem_univ _,h⟩⟩
        exact ⟨.inl (.inr c),congrArg Subtype.val e⟩
      · obtain ⟨c,e⟩ := he.surjective ⟨l,mem_filter.mpr ⟨mem_univ _,h⟩⟩
        exact ⟨.inl (.inl c),congrArg Subtype.val e⟩
    let rr : RowCoordinates ≃ Point := Equiv.ofBijective back ⟨binj,bonto⟩
    let lift (p : ↥Sᶜ) : ↥(Sᶜ.image B) := ⟨B p.val,mem_image.mpr ⟨p.val,p.property,rfl⟩⟩
    have einj : Function.Injective lift := by
      intro x y eq
      exact Subtype.ext (bInj x.property y.property (congrArg Subtype.val eq))
    have eonto : Function.Surjective lift := by
      intro K
      obtain ⟨p,hp,eq⟩ := mem_image.mp K.property
      exact ⟨⟨p,hp⟩,Subtype.ext eq⟩
    let ee : ↥Sᶜ ≃ ↥(Sᶜ.image B) := Equiv.ofBijective lift ⟨einj,eonto⟩
    let get (K : ↥(Sᶜ.image B)) := (ee.symm K).val
    have eqGet (K) : B (get K) = K.val := congrArg Subtype.val (ee.apply_symm_apply K)
    have getOut (K) : get K ∉ S := mem_compl.mp (ee.symm K).property
    let backPt : PointCoordinates (Sᶜ.image B) → Point :=
      Sum.elim (fun i => (pts i).val) get
    have pinj : Function.Injective backPt := by
      intro x y eq
      rcases x with i|K <;> rcases y with j|J
      · exact congrArg Sum.inl (pts.injective (Subtype.ext eq))
      · change (pts i).val = get J at eq
        exact (getOut J (eq ▸ (pts i).property)).elim
      · change get K = (pts j).val at eq
        exact (getOut K (eq.symm ▸ (pts j).property)).elim
      · exact congrArg Sum.inr (ee.symm.injective (Subtype.ext eq))
    have ponto : Function.Surjective backPt := by
      intro p
      by_cases hp : p ∈ S
      · obtain ⟨i,ei⟩ := pts.surjective ⟨p,hp⟩
        exact ⟨.inl i,congrArg Subtype.val ei⟩
      · let v : ↥Sᶜ := ⟨p,mem_compl.mpr hp⟩
        exact ⟨.inr (ee v),congrArg Subtype.val (ee.symm_apply_apply v)⟩
    let pp : PointCoordinates (Sᶜ.image B) ≃ Point := Equiv.ofBijective backPt ⟨pinj,ponto⟩
    have uniqueCenter (c) : ∃ center : Interior, ∀ i : Interior,
        I (light c) (pts i).val = true ↔ i = center := by
      have count := count_relabel S pts (fun p => I (light c) p = true)
      have one : (univ.filter fun i : Interior => I (light c) (pts i).val = true).card = 1 :=
        count.trans (lsize c)
      obtain ⟨x,hx⟩ := card_eq_one.mp one
      refine ⟨x,fun i => ?_⟩
      have h := Finset.ext_iff.mp hx i
      simpa using h
    choose center hcenter using uniqueCenter
    let mask (c) := (Sᶜ.filter fun p => I (light c) p = true).image B
    let L : Family := fun c => (center c,mask c)
    have maskMem (c) (K : ↥(Sᶜ.image B)) :
        K.val ∈ mask c ↔ I (light c) (get K) = true := by
      constructor
      · intro hk
        obtain ⟨p,hp,eq⟩ := mem_image.mp hk
        have e := bInj (mem_filter.mp hp).1 (mem_compl.mpr (getOut K)) (eq.trans (eqGet K).symm)
        exact e ▸ (mem_filter.mp hp).2
      · intro h
        exact mem_image.mpr ⟨get K,mem_filter.mpr ⟨mem_compl.mpr (getOut K),h⟩,eqGet K⟩
    have tens : TenSets (Sᶜ.image B) L := by
      intro c
      refine ⟨image_subset_image (filter_subset _ _),?_⟩
      change ((Sᶜ.filter _).image B).card = 10
      rw [card_image_of_injOn (bInj.mono (filter_subset _ _))]
      have dis : Disjoint (Sᶜ.filter (fun p => I (light c) p = true)) (S.filter (fun p => I (light c) p = true)) :=
        disjoint_left.mpr fun p hc hs => mem_compl.mp (mem_filter.mp hc).1 (mem_filter.mp hs).1
      have total := card_union_of_disjoint dis
      rw [← filter_union,show Sᶜ ∪ S = univ by ext p; by_cases hp : p ∈ S <;> simp [hp],rowSize] at total
      have one := lsize c
      change (S.filter _).card = 1 at one
      omega
    have mat : I = rowMatrix A L rr pp := by
      funext r p
      obtain ⟨r,rfl⟩ := rr.surjective r
      obtain ⟨p,rfl⟩ := pp.surjective p
      simp only [rowMatrix, Equiv.symm_apply_apply]
      rcases r with r|c <;> rcases p with i|K
      · change I (line r) (pts i).val = decide (i ∈ A r)
        simp [memA]
      · change I (line r) (get K) = decide (r ∈ K.val)
        rw [← eqGet K]; simp [memB]
      · change I (light c) (pts i).val = decide (i = center c)
        simp [← hcenter c i]
      · change I (light c) (get K) = decide (K.val ∈ mask c)
        simp [maskMem]
    refine ⟨L,rr,pp,tens,mat,?_⟩
    ext p
    constructor
    · intro hp
      obtain ⟨i,ei⟩ := pts.surjective ⟨p,hp⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val ei⟩
    · intro hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact (pts i).property

  refine ⟨A,Sᶜ.image B,⟨fun a => (cardA _).trans (hi a),fun b => (cardA _).trans (mi b),?_⟩,
    ⟨?_,?_,?_,?_,?_,?_⟩,coordinates⟩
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

/-- The four projective-incidence laws on coordinate-labelled points and lines. -/
private def Plane (I : Point → Point → Bool) : Prop :=
  (∀ l, (univ.filter fun p => I l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => I l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true) ∧
  ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true

private def Shape (I : Point → Point → Bool) (S : Finset Point) : Prop :=
  S.card = 19 ∧ (∀ l, sec I S l = 1 ∨ sec I S l = 3 ∨ sec I S l = 5) ∧
  ((univ.filter fun l => sec I S l = 1).card = 68 ∧
    (univ.filter fun l => sec I S l = 3).card = 37 ∧
    (univ.filter fun l => sec I S l = 5).card = 6) ∧
  ∀ p, pencil I S p 3 + 2*pencil I S p 5 = if p ∈ S then 9 else 4

/-- The light ten-sets complete the graph on exterior blocks: two disjoint
exterior blocks share a unique light line. The inside center groups partition
exactly those exterior blocks still needing a join to that center. -/
private def LightGraph (A : Supports) (blocks : Finset (Finset Row)) (L : Family) : Prop :=
  (∀ c, ∀ B ∈ (L c).2, ∀ K ∈ (L c).2, B ≠ K → Disjoint B K) ∧
  (∀ B ∈ blocks, ∀ K ∈ blocks, B ≠ K → Disjoint B K →
    ∃! c : Fin 68, B ∈ (L c).2 ∧ K ∈ (L c).2) ∧
  (∀ c, ∀ B ∈ (L c).2, ∀ r ∈ B, (L c).1 ∉ A r) ∧
  ∀ i : Interior, ∀ B ∈ blocks, (∀ r ∈ B, i ∉ A r) →
    ∃! c : Fin 68, i = (L c).1 ∧ B ∈ (L c).2

theorem light_graph_of_plane {A : Supports} {blocks : Finset (Finset Row)} {L : Family}
    {rows : RowCoordinates ≃ Point} {pts : PointCoordinates blocks ≃ Point}
    (ten : TenSets blocks L) (geom : Plane (rowMatrix A L rows pts)) : LightGraph A blocks L := by
  have pair (p q : PointCoordinates blocks) (ne : p ≠ q) :
      ∃! r : RowCoordinates, evaluate A L r p = true ∧ evaluate A L r q = true := by
    obtain ⟨r,h,uniq⟩ := geom.2.2.2 (pts p) (pts q) (pts.injective.ne ne)
    refine ⟨rows.symm r,by simpa [rowMatrix] using h,?_⟩
    intro s hs
    apply rows.injective
    rw [rows.apply_symm_apply]
    exact uniq (rows s) (by simpa [rowMatrix] using hs)
  refine ⟨?_,?_,?_,?_⟩
  · intro c B hb K hk ne
    let b : ↥blocks := ⟨B,(ten c).1 hb⟩
    let k : ↥blocks := ⟨K,(ten c).1 hk⟩
    have neq : (Sum.inr b : PointCoordinates blocks) ≠ Sum.inr k :=
      fun e => ne (congrArg Subtype.val (Sum.inr.inj e))
    obtain ⟨_,_,only⟩ := pair _ _ neq
    refine disjoint_left.mpr (fun r hr hs => ?_)
    have a := only (.inl r) (by simpa [evaluate,b,k] using And.intro hr hs)
    have d := only (.inr c) (by simpa [evaluate,b,k] using And.intro hb hk)
    cases a.trans d.symm
  · intro B hb K hk ne dis
    let b : ↥blocks := ⟨B,hb⟩
    let k : ↥blocks := ⟨K,hk⟩
    have neq : (Sum.inr b : PointCoordinates blocks) ≠ Sum.inr k :=
      fun e => ne (congrArg Subtype.val (Sum.inr.inj e))
    obtain ⟨r,hit,only⟩ := pair _ _ neq
    rcases r with r|c
    · have both : r ∈ B ∧ r ∈ K := by simpa [evaluate,b,k] using hit
      exact (disjoint_left.mp dis both.1 both.2).elim
    · refine ⟨c,by simpa [evaluate,b,k] using hit,?_⟩
      intro d hd
      exact Sum.inr.inj (only (.inr d) (by simpa [evaluate,b,k] using hd))
  · intro c B hb r hr hi
    let b : ↥blocks := ⟨B,(ten c).1 hb⟩
    obtain ⟨_,_,only⟩ := pair (.inl (L c).1) (.inr b) (by simp)
    have a := only (.inl r) (by simpa [evaluate,b] using And.intro hi hr)
    have d := only (.inr c) (by simp [evaluate,b,hb])
    cases a.trans d.symm
  · intro i B hb missing
    let b : ↥blocks := ⟨B,hb⟩
    obtain ⟨r,hit,only⟩ := pair (.inl i) (.inr b) (by simp)
    rcases r with r|c
    · have both : i ∈ A r ∧ r ∈ B := by simpa [evaluate,b] using hit
      exact (missing r both.2 both.1).elim
    · refine ⟨c,by simpa [evaluate,b] using hit,?_⟩
      intro d hd
      exact Sum.inr.inj (only (.inr d) (by simpa [evaluate,b] using hd))

private def FullExtension (A : Supports) (blocks : Finset (Finset Row)) : Prop :=
  ∃ (L : Family) (rows : RowCoordinates ≃ Point) (pts : PointCoordinates blocks ≃ Point),
    TenSets blocks L ∧ LightGraph A blocks L ∧
    Plane (rowMatrix A L rows pts) ∧ Shape (rowMatrix A L rows pts) (InteriorLabels pts)

theorem incidence_witness_iff :
    (∃ (I : Point → Point → Bool) (S : Finset Point), Plane I ∧ Shape I S) ↔
    ∃ (A : Supports) (blocks : Finset (Finset Row)),
      InteriorDesign A ∧ ExteriorPartition A blocks ∧ FullExtension A blocks := by
  constructor
  · rintro ⟨I,S,hp,hs⟩
    obtain ⟨A,bs,inside,ext,L,rows,pts,ten,mat,points⟩ := encode_profile I S hp.1 hp.2.2.1 hp.2.2.2
      hs.1 hs.2.1 hs.2.2.1.1 hs.2.2.1.2.1 hs.2.2.1.2.2
      (fun p h => by simpa only [if_neg h] using hs.2.2.2 p)
    exact ⟨A,bs,inside,ext,L,rows,pts,ten,light_graph_of_plane ten (mat ▸ hp),mat ▸ hp,points ▸ mat ▸ hs⟩
  · rintro ⟨A,bs,_,_,L,rows,pts,_,_,hp,hs⟩
    exact ⟨_,_,hp,hs⟩

theorem indicator_eq_three_secants (I : Point → Point → Bool) (S : Finset Point)
    (profile : ∀ p, pencil I S p 3 + 2 * pencil I S p 5 = if p ∈ S then 9 else 4) (p : Point) :
    (if p ∈ S then (1 : ZMod 2) else 0) =
      ∑ l : Point, (if sec I S l = 3 then (1 : ZMod 2) else 0) * (if I l p = true then 1 else 0) := by
  have count : (∑ l : Point, (if sec I S l = 3 then (1 : ZMod 2) else 0) *
        (if I l p = true then 1 else 0)) = (pencil I S p 3 : ZMod 2) := by
    calc
      _ = ∑ l : Point, (if sec I S l = 3 ∧ I l p = true then (1 : ZMod 2) else 0) := by
        apply sum_congr rfl
        intro l _
        by_cases h : sec I S l = 3 <;> simp [h]
      _ = _ := by rw [← sum_filter]; simp [pencil]
  rw [count]
  have he := congrArg (fun x : ℕ => (x : ZMod 2)) (profile p)
  by_cases hp : p ∈ S <;> push_cast at he <;> simp [hp, show (2:ZMod 2)=0 by decide] at he ⊢ <;> simpa only [show (9:ZMod 2)=1 by decide, show (4:ZMod 2)=0 by decide] using he.symm

theorem profile_dual (I : Point → Point → Bool) (S : Finset Point)
    (profile : ∀ p, pencil I S p 3 + 2 * pencil I S p 5 = if p ∈ S then 9 else 4)
    (z : Point → ZMod 2) (hz : ∀ l, (∑ p, (if I l p = true then (1 : ZMod 2) else 0)*z p) = 0) :
    (∑ p ∈ S, z p) = 0 := by
  calc
    _ = ∑ p : Point, (if p ∈ S then (1 : ZMod 2) else 0)*z p := by
      simp [ite_mul]
    _ = ∑ p : Point, ∑ l : Point, (if sec I S l = 3 then (1 : ZMod 2) else 0) *
          ((if I l p = true then 1 else 0)*z p) := by
      apply sum_congr rfl
      intro p _
      rw [indicator_eq_three_secants I S profile p, sum_mul]
      simp only [mul_assoc]
    _ = 0 := by
      rw [sum_comm]
      simp_rw [← mul_sum, hz, mul_zero]
      simp

theorem registered_exclusion_iff :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2.H2 ↔
      ¬ ∃ (A : Supports) (blocks : Finset (Finset Row)),
        InteriorDesign A ∧ ExteriorPartition A blocks ∧ FullExtension A blocks := by
  rw [← incidence_witness_iff]
  constructor
  · intro no
    rintro ⟨I,S,hp,hs⟩
    exact no I hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 ⟨S,hs,profile_dual I S hs.2.2.2⟩
  · intro no I rows cols rp cp
    dsimp only
    rintro ⟨S,hs,_⟩
    exact no ⟨I,S,⟨rows,cols,rp,cp⟩,hs⟩

theorem plane_from_pairs (I : Point → Point → Bool)
    (rowSize : ∀ l, (univ.filter fun p => I l p = true).card = 11)
    (pair : ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true) : Plane I := by
  let R (l : Point) := univ.filter fun p => I l p = true
  let C (p : Point) := univ.filter fun l => I l p = true
  have row (p l) : p ∈ R l ↔ I l p = true := by simp [R]
  have col (l p) : l ∈ C p ↔ I l p = true := by simp [C]
  have uniq {r s p q} (ne : p ≠ q) (rp : I r p = true) (rq : I r q = true)
      (sp : I s p = true) (sq : I s q = true) : r = s := by
    obtain ⟨_,_,u⟩ := pair p q ne
    exact (u r ⟨rp,rq⟩).trans (u s ⟨sp,sq⟩).symm
  have colSize (p : Point) : (C p).card = 11 := by
    have cover : (C p).biUnion (fun l => (R l).erase p) = univ.erase p := by
      ext q
      constructor
      · intro h
        obtain ⟨l,_,hq⟩ := mem_biUnion.mp h
        exact mem_erase.mpr ⟨(mem_erase.mp hq).1,mem_univ _⟩
      · intro h
        obtain ⟨l,⟨lp,lq⟩,_⟩ := pair p q (mem_erase.mp h).1.symm
        exact mem_biUnion.mpr ⟨l,(col _ _).mpr lp,mem_erase.mpr ⟨(mem_erase.mp h).1,(row _ _).mpr lq⟩⟩
    have sep : (↑(C p) : Set Point).PairwiseDisjoint (fun l => (R l).erase p) := by
      intro l hl m hm ne
      apply disjoint_left.mpr
      intro q ql qm
      obtain ⟨np,ql⟩ := mem_erase.mp ql
      exact ne (uniq np.symm ((col _ _).mp hl) ((row _ _).mp ql) ((col _ _).mp hm)
        ((row _ _).mp (mem_erase.mp qm).2))
    have cnt (l) (hl : l ∈ C p) : ((R l).erase p).card = 10 := by
      rw [card_erase_of_mem ((row _ _).mpr ((col _ _).mp hl))]
      have h : (R l).card = 11 := rowSize l
      omega
    have e := card_biUnion sep
    rw [cover,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at e
    have e' := sum_congr (s₁ := C p) rfl cnt
    simp only [sum_const,smul_eq_mul] at e'
    omega
  refine ⟨rowSize,colSize,?_,pair⟩
  intro l m ne
  let covered := (R l).biUnion fun p => (C p).erase l
  have sep : (↑(R l) : Set Point).PairwiseDisjoint (fun p => (C p).erase l) := by
    intro p hp q hq pq
    apply disjoint_left.mpr
    intro r hrp hrq
    obtain ⟨nr,rp⟩ := mem_erase.mp hrp
    exact nr (uniq pq ((col _ _).mp rp) ((col _ _).mp (mem_erase.mp hrq).2)
      ((row _ _).mp hp) ((row _ _).mp hq))
  have cnt (p) (hp : p ∈ R l) : ((C p).erase l).card = 10 := by
    rw [card_erase_of_mem ((col _ _).mpr ((row _ _).mp hp)), colSize]
  have sizeCov : covered.card = 110 := by
    change ((R l).biUnion _).card = 110
    rw [card_biUnion sep,sum_congr rfl cnt]
    simp [show (R l).card = 11 from rowSize l]
  have sub : covered ⊆ univ.erase l := by
    intro r hr
    obtain ⟨p,_,rp⟩ := mem_biUnion.mp hr
    exact mem_erase.mpr ⟨(mem_erase.mp rp).1,mem_univ _⟩
  have same := eq_of_subset_of_card_le sub (by rw [sizeCov]; simp)
  have mm : m ∈ covered := same ▸ mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  obtain ⟨p,pl,pm⟩ := mem_biUnion.mp mm
  have lp := (row _ _).mp pl
  have mp := (col _ _).mp (mem_erase.mp pm).2
  refine ⟨p,⟨lp,mp⟩,?_⟩
  rintro q ⟨lq,mq⟩
  by_contra qne
  exact ne (uniq qne lq lp mq mp)

theorem point_pairs_of_light_graph {A : Supports} {bs : Finset (Finset Row)} {L : Family}
    (inside : InteriorDesign A) (ext : ExteriorPartition A bs) (light : LightGraph A bs L)
    (p q : PointCoordinates bs) (ne : p ≠ q) :
    ∃! r : RowCoordinates, evaluate A L r p = true ∧ evaluate A L r q = true := by
  obtain ⟨_,_,_,_,clq,exuniq⟩ := ext
  obtain ⟨lclq,lcover,mclq,mcover⟩ := light
  have mixed (i : Interior) (b : ↥bs) :
      ∃! r : RowCoordinates, evaluate (blocks := bs) A L r (.inl i) = true ∧ evaluate (blocks := bs) A L r (.inr b) = true := by
    by_cases old : ∃ r ∈ b.val, i ∈ A r
    · obtain ⟨r,hr,ir⟩ := old
      refine ⟨.inl r,by simp [evaluate,hr,ir],?_⟩
      rintro (s|c) hs
      · have h : i ∈ A s ∧ s ∈ b.val := by simpa [evaluate] using hs
        apply congrArg Sum.inl
        by_contra n
        exact disjoint_left.mp (clq _ b.property s h.2 r hr n) h.1 ir
      · have h : i = (L c).1 ∧ b.val ∈ (L c).2 := by simpa [evaluate] using hs
        exact (mclq c _ h.2 r hr (h.1 ▸ ir)).elim
    · have miss : ∀ r ∈ b.val, i ∉ A r := fun r hr ir => old ⟨r,hr,ir⟩
      obtain ⟨c,h,only⟩ := mcover i _ b.property miss
      refine ⟨.inr c,by simpa [evaluate] using h,?_⟩
      rintro (s|d) hs
      · have h : i ∈ A s ∧ s ∈ b.val := by simpa [evaluate] using hs
        exact (miss s h.2 h.1).elim
      · exact congrArg Sum.inr (only d (by simpa [evaluate] using hs))
  rcases p with i|b <;> rcases q with j|k
  · obtain ⟨r,h,only⟩ := inside.2.2 i j (fun e => ne (congrArg Sum.inl e))
    refine ⟨.inl r,by simpa [evaluate] using h,?_⟩
    rintro (s|c) hs
    · exact congrArg Sum.inl (only s (by simpa [evaluate] using hs))
    · have hh : i = (L c).1 ∧ j = (L c).1 := by simpa [evaluate] using hs
      exact (ne (congrArg Sum.inl (hh.1.trans hh.2.symm))).elim
  · exact mixed i k
  · obtain ⟨r,h,u⟩ := mixed j b
    exact ⟨r,⟨h.2,h.1⟩,fun s hs => u s ⟨hs.2,hs.1⟩⟩
  · have distinct : b.val ≠ k.val := fun e => ne (congrArg Sum.inr (Subtype.ext e))
    by_cases old : ∃ r ∈ b.val, r ∈ k.val
    · obtain ⟨r,rb,rk⟩ := old
      refine ⟨.inl r,by simp [evaluate,rb,rk],?_⟩
      rintro (s|c) hs
      · have h : s ∈ b.val ∧ s ∈ k.val := by simpa [evaluate] using hs
        apply congrArg Sum.inl
        by_contra n
        obtain ⟨_,_,only⟩ := exuniq s r n (clq _ b.property s h.1 r rb n)
        exact distinct ((only _ ⟨b.property,h.1,rb⟩).trans (only _ ⟨k.property,h.2,rk⟩).symm)
      · have h : b.val ∈ (L c).2 ∧ k.val ∈ (L c).2 := by simpa [evaluate] using hs
        exact (disjoint_left.mp (lclq c _ h.1 _ h.2 distinct) rb rk).elim
    · have dis : Disjoint b.val k.val := disjoint_left.mpr (fun r rb rk => old ⟨r,rb,rk⟩)
      obtain ⟨c,h,only⟩ := lcover _ b.property _ k.property distinct dis
      refine ⟨.inr c,by simpa [evaluate] using h,?_⟩
      rintro (s|d) hs
      · have h : s ∈ b.val ∧ s ∈ k.val := by simpa [evaluate] using hs
        exact (disjoint_left.mp dis h.1 h.2).elim
      · exact congrArg Sum.inr (only d (by simpa [evaluate] using hs))


private theorem sum_in_sub {X : Type} [Fintype X] [DecidableEq X] (T : Finset X)
    (f : X → Prop) [DecidablePred f] :
    (∑ x : ↥T, (if f x.val then 1 else 0 : ℕ)) = (T.filter f).card := by
  rw [← sum_filter]
  simp only [sum_const,smul_eq_mul,mul_one]
  let g : ↥T → X := Subtype.val
  have same : (univ.filter (fun x : ↥T => f x.val)).image g = T.filter f := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨z,hz⟩,hi,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨hz,(mem_filter.mp hi).2⟩
    · intro hx
      obtain ⟨xt,fx⟩ := mem_filter.mp hx
      exact mem_image.mpr ⟨⟨x,xt⟩,mem_filter.mpr ⟨mem_univ _,fx⟩,rfl⟩
  rw [← same,card_image_of_injective _ Subtype.val_injective]

theorem geometry_of_light_graph {A : Supports} {bs : Finset (Finset Row)} {L : Family}
    (inside : InteriorDesign A) (ext : ExteriorPartition A bs) (ten : TenSets bs L)
    (light : LightGraph A bs L) (rr : RowCoordinates ≃ Point) (pp : PointCoordinates bs ≃ Point) :
    Plane (rowMatrix A L rr pp) := by
  let I := rowMatrix A L rr pp
  have hits (r p) : I (rr r) (pp p) = evaluate A L r p := by simp [I,rowMatrix]
  apply plane_from_pairs
  · intro x
    obtain ⟨r,rfl⟩ := rr.surjective x
    have calc1 : (univ.filter fun p => I (rr r) p = true).card =
        (∑ i : Interior, (if evaluate (blocks := bs) A L r (.inl i) = true then 1 else 0 : ℕ)) +
        (∑ b : ↥bs, (if evaluate A L r (.inr b) = true then 1 else 0 : ℕ)) := by
      calc
        _ = ∑ p : Point, (if I (rr r) p = true then 1 else 0 : ℕ) := by
          rw [← sum_filter]; simp
        _ = ∑ p : PointCoordinates bs, (if I (rr r) (pp p) = true then 1 else 0 : ℕ) :=
          (pp.sum_comp _).symm
        _ = _ := by simp only [hits,Fintype.sum_sum_type]
    change (univ.filter fun p => I (rr r) p = true).card = 11
    rw [calc1]
    rcases r with (a|b)|c
    · simp only [evaluate,decide_eq_true_eq,Finset.sum_boole]
      have h := sum_in_sub bs (fun B => Sum.inl a ∈ B)
      simp only [Finset.sum_boole] at h
      rw [h,ext.2.1 a]
      simp [inside.1]
    · simp only [evaluate,decide_eq_true_eq,Finset.sum_boole]
      have h := sum_in_sub bs (fun B => Sum.inr b ∈ B)
      simp only [Finset.sum_boole] at h
      rw [h,ext.2.2.1 b]
      simp [inside.2.1]
    · simp only [evaluate,decide_eq_true_eq,Finset.sum_boole]
      have h := sum_in_sub bs (fun B => B ∈ (L c).2)
      simp only [Finset.sum_boole] at h
      rw [h]
      have same : bs.filter (fun B => B ∈ (L c).2) = (L c).2 := by
        ext B; simp only [mem_filter]; exact ⟨And.right,fun b => ⟨(ten c).1 b,b⟩⟩
      rw [same,(ten c).2, show (univ.filter fun x : Interior => x = (L c).1) = {(L c).1} by ext; simp]
      simp
  · intro p q ne
    obtain ⟨x,rfl⟩ := pp.surjective p
    obtain ⟨y,rfl⟩ := pp.surjective q
    obtain ⟨r,h,only⟩ := point_pairs_of_light_graph inside ext light x y (fun e => ne (congrArg pp e))
    refine ⟨rr r,by simpa [rowMatrix] using h,?_⟩
    intro s hs
    obtain ⟨t,rfl⟩ := rr.surjective s
    exact congrArg rr (only t (by simpa [rowMatrix] using hs))


private theorem local_profile (I : Point → Point → Bool) (S : Finset Point) (geom : Plane I)
    (size : S.card = 19) (types : ∀ l, sec I S l = 1 ∨ sec I S l = 3 ∨ sec I S l = 5)
    (p : Point) : pencil I S p 3 + 2*pencil I S p 5 = if p ∈ S then 9 else 4 := by
  let C := univ.filter fun l => I l p = true
  have num : C.card = 11 := geom.2.1 p
  have count (q : Point) : (C.filter fun l => I l q = true).card = 1 + (if q = p then 10 else 0) := by
    by_cases ep : q = p
    · subst q
      have same : (C.filter fun l => I l p = true) = C := by ext l; simp [C]
      rw [same,num]; simp
    · obtain ⟨l,hl,uniq⟩ := geom.2.2.2 p q (fun eq => ep eq.symm)
      have one : (C.filter fun r => I r q = true) = {l} := by
        ext r
        simp only [C,mem_filter,mem_univ,true_and,mem_singleton]
        exact ⟨fun h => uniq _ h,fun h => h ▸ hl⟩
      simp [one,ep]
  have mass : (∑ l ∈ C, sec I S l) = 19 + (if p ∈ S then 10 else 0) := by
    calc
      _ = ∑ l ∈ C, ∑ q ∈ S, (if I l q = true then 1 else 0 : ℕ) := by
        apply sum_congr rfl; intro l _; rw [← sum_filter]; simp [sec]
      _ = ∑ q ∈ S, (1 + (if q = p then 10 else 0)) := by rw [sum_comm]; simp [count]
      _ = _ := by rw [sum_add_distrib]; simp [size]
  have countType (j : ℕ) : (∑ l ∈ C, (if sec I S l = j then 1 else 0 : ℕ)) = pencil I S p j := by
    rw [← sum_filter]
    simp [C,pencil,filter_filter,and_comm]
  have per (l) : sec I S l = 1 + 2*(if sec I S l = 3 then 1 else 0) +
      4*(if sec I S l = 5 then 1 else 0) := by
    rcases types l with e|e|e <;> simp [e]
  have eq := sum_congr (s₁ := C) rfl (fun l _ => per l)
  simp only [sum_add_distrib,← mul_sum,countType,sum_const,smul_eq_mul,mul_one,num,mass] at eq
  by_cases hp : p ∈ S <;> simp only [hp,if_true,if_false] at eq ⊢ <;> omega

private abbrev rowWeight : RowCoordinates → ℕ
  | .inl (.inl _) => 5
  | .inl (.inr _) => 3
  | .inr _ => 1

theorem shape_of_light_graph {A : Supports} {bs : Finset (Finset Row)} {L : Family}
    (inside : InteriorDesign A) (ext : ExteriorPartition A bs) (ten : TenSets bs L)
    (light : LightGraph A bs L) (rr : RowCoordinates ≃ Point) (pp : PointCoordinates bs ≃ Point) :
    Shape (rowMatrix A L rr pp) (InteriorLabels pp) := by
  let I := rowMatrix A L rr pp
  let S := InteriorLabels pp
  let g (i : Interior) := pp (.inl i)
  have inj : Function.Injective g := pp.injective.comp Sum.inl_injective
  have sz : S.card = 19 := by
    change (univ.image g).card = 19
    rw [card_image_of_injective _ inj]; simp
  have sizeRow (r : RowCoordinates) : sec I S (rr r) = rowWeight r := by
    have eq : S.filter (fun x => I (rr r) x = true) =
        (univ.filter (fun i => evaluate (blocks := bs) A L r (.inl i) = true)).image g := by
      ext x
      simp only [S,InteriorLabels,mem_filter,mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨⟨i,rfl⟩,hi⟩
        exact ⟨i,by simpa [I,rowMatrix] using hi,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,rfl⟩,by simpa [I,rowMatrix,g] using hi⟩
    change (S.filter (fun x => I (rr r) x = true)).card = _
    rw [eq,card_image_of_injective _ inj]
    rcases r with (a|b)|c
    · simpa [evaluate,rowWeight] using inside.1 a
    · simpa [evaluate,rowWeight] using inside.2.1 b
    · have one : (univ.filter fun i : Interior => i = (L c).1) = {(L c).1} := by ext; simp
      simp only [evaluate,decide_eq_true_eq,one,card_singleton,rowWeight]
  have types (l : Point) : sec I S l = 1 ∨ sec I S l = 3 ∨ sec I S l = 5 := by
    obtain ⟨r,rfl⟩ := rr.surjective l
    rw [sizeRow]; rcases r with (a|b)|c <;> decide +revert
  have count (j : ℕ) : (univ.filter fun l => sec I S l = j).card =
      (if 5 = j then 6 else 0) + (if 3 = j then 37 else 0) + (if 1 = j then 68 else 0) := by
    calc
      _ = ∑ l : Point, (if sec I S l = j then 1 else 0 : ℕ) := by rw [← sum_filter]; simp
      _ = ∑ r : RowCoordinates, (if sec I S (rr r) = j then 1 else 0 : ℕ) := (rr.sum_comp _).symm
      _ = _ := by
        simp only [sizeRow,Fintype.sum_sum_type,rowWeight]
        by_cases e : 5 = j <;> by_cases f : 3 = j <;> by_cases g : 1 = j <;> simp [e,f,g] <;> omega
  refine ⟨sz,types,⟨by simpa using count 1,by simpa using count 3,by simpa using count 5⟩,?_⟩
  exact local_profile I S (geometry_of_light_graph inside ext ten light rr pp) sz types



/-- Completion uses only residual graph constraints and ten-element sets. -/
private def GraphExtension (A : Supports) (bs : Finset (Finset Row)) : Prop :=
  ∃ L : Family, TenSets bs L ∧ LightGraph A bs L

theorem full_extension_iff_graph_extension {A : Supports} {bs : Finset (Finset Row)}
    (inside : InteriorDesign A) (ext : ExteriorPartition A bs) :
    FullExtension A bs ↔ GraphExtension A bs := by
  constructor
  · rintro ⟨L,_,_,t,g,_,_⟩
    exact ⟨L,t,g⟩
  · rintro ⟨L,t,g⟩
    let rr : RowCoordinates ≃ Point := Fintype.equivFinOfCardEq (by simp [RowCoordinates,Row])
    let pp : PointCoordinates bs ≃ Point := Fintype.equivFinOfCardEq (by simp [PointCoordinates,ext.1])
    exact ⟨L,rr,pp,t,g,geometry_of_light_graph inside ext t g rr pp,
      shape_of_light_graph inside ext t g rr pp⟩

theorem registered_exclusion_iff_graph_extension :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2.H2 ↔
    ¬ ∃ (A : Supports) (bs : Finset (Finset Row)),
      InteriorDesign A ∧ ExteriorPartition A bs ∧ GraphExtension A bs := by
  rw [registered_exclusion_iff]
  constructor
  · rintro no ⟨A,bs,d,e,g⟩
    exact no ⟨A,bs,d,e,(full_extension_iff_graph_extension d e).mpr g⟩
  · rintro no ⟨A,bs,d,e,g⟩
    exact no ⟨A,bs,d,e,(full_extension_iff_graph_extension d e).mp g⟩


private def heavyAt (A : Supports) (p : Interior) := univ.filter fun a : Fin 6 => p ∈ A (.inl a)
private def presentPairs (A : Supports) :=
  univ.biUnion fun p : Interior => (heavyAt A p).powersetCard 2
private def omittedPairs (A : Supports) := (univ : Finset (Fin 6)).powersetCard 2 \ presentPairs A

theorem four_missing_pairs {A : Supports} (hA : InteriorDesign A) :
    (omittedPairs A).card ≤ 4 := by
  have mass : (∑ p : Interior, (heavyAt A p).card) = 30 := by
    calc
      _ = ∑ p : Interior, ∑ a : Fin 6, (if p ∈ A (.inl a) then 1 else 0 : ℕ) := by
        apply sum_congr rfl; intro p _; rw [← sum_filter]; simp [heavyAt]
      _ = ∑ a : Fin 6, (A (.inl a)).card := by
        rw [sum_comm]; simp
      _ = 30 := by simp [hA.1]
  have linear (p q : Interior) (ne : p ≠ q) :
      Disjoint ((heavyAt A p).powersetCard 2) ((heavyAt A q).powersetCard 2) := by
    apply disjoint_left.mpr
    intro e hp hq
    obtain ⟨ep,ec⟩ := mem_powersetCard.mp hp
    have eq := (mem_powersetCard.mp hq).1
    obtain ⟨a,ha,b,hb,ane⟩ := one_lt_card.mp (show 1 < e.card by omega)
    obtain ⟨_,_,uniq⟩ := hA.2.2 p q ne
    have hit (r : Fin 6) (hr : r ∈ e) :
        p ∈ A (.inl r) ∧ q ∈ A (.inl r) := ⟨(mem_filter.mp (ep hr)).2,(mem_filter.mp (eq hr)).2⟩
    exact ane (Sum.inl.inj ((uniq _ (hit a ha)).trans (uniq _ (hit b hb)).symm))
  have count : (presentPairs A).card = ∑ p : Interior, ((heavyAt A p).powersetCard 2).card :=
    card_biUnion (fun p _ q _ ne => linear p q ne)
  have point (p : Interior) : (heavyAt A p).card ≤ 1 + ((heavyAt A p).powersetCard 2).card := by
    rw [card_powersetCard]
    have cap : (heavyAt A p).card ≤ 6 := card_le_univ _
    generalize (heavyAt A p).card = c at cap ⊢
    interval_cases c <;> decide
  have lb := sum_le_sum (s := (univ : Finset Interior)) (fun p _ => point p)
  rw [sum_add_distrib,←count,mass] at lb
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at lb
  have sub : presentPairs A ⊆ (univ : Finset (Fin 6)).powersetCard 2 := by
    intro e he
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp he
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hx).2⟩
  rw [omittedPairs,card_sdiff_of_subset sub,card_powersetCard,card_univ,Fintype.card_fin]
  change 15 - (presentPairs A).card ≤ 4
  omega

private abbrev labels (B : Finset Row) := univ.filter fun a : Fin 6 => Sum.inl a ∈ B

theorem block_census {A : Supports} {blocks : Finset (Finset Row)}
    (inside : InteriorDesign A) (part : ExteriorPartition A blocks) :
    let t := (blocks.filter fun B => heavy B = 2).card
    let u := (blocks.filter fun B => heavy B = 1).card
    let v := (blocks.filter fun B => heavy B = 0).card
    t ≤ 4 ∧ 2*t + u = 36 ∧ v = 56+t := by
  dsimp only
  obtain ⟨size,grade,_,shape,clq,unique⟩ := part
  let T := blocks.filter fun B => heavy B = 2
  have memLabels (B : Finset Row) (a : Fin 6) : a ∈ labels B ↔ Sum.inl a ∈ B := by simp [labels]
  have image : T.image labels ⊆ omittedPairs A := by
    intro F hf
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hf
    obtain ⟨hb,two⟩ := mem_filter.mp hB
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,two⟩,?_⟩
    intro h
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp h
    have sub := (mem_powersetCard.mp hp).1
    obtain ⟨a,ha,b,hb',ne⟩ := one_lt_card.mp (show 1 < (labels B).card by change 1 < heavy B; omega)
    have dis := clq B hb _ ((memLabels _ _).mp ha) _ ((memLabels _ _).mp hb')
      (fun eq => ne (Sum.inl.inj eq))
    exact disjoint_left.mp dis (mem_filter.mp (sub ha)).2 (mem_filter.mp (sub hb')).2
  have inj : Set.InjOn labels (↑T : Set (Finset Row)) := by
    intro B hB K hK eq
    obtain ⟨hb,two⟩ := mem_filter.mp hB
    have hk := (mem_filter.mp hK).1
    obtain ⟨a,ha,b,hb',ne⟩ := one_lt_card.mp (show 1 < (labels B).card by change 1 < heavy B; omega)
    have hn : (Sum.inl a : Row) ≠ Sum.inl b := fun eq => ne (Sum.inl.inj eq)
    have haB := (memLabels _ _).mp ha
    have hbB := (memLabels _ _).mp hb'
    have dis := clq B hb _ haB _ hbB hn
    obtain ⟨_,_,only⟩ := unique _ _ hn dis
    exact (only B ⟨hb,haB,hbB⟩).trans
      (only K ⟨hk,(memLabels _ _).mp (eq ▸ ha),(memLabels _ _).mp (eq ▸ hb')⟩).symm
  have cap := card_le_card image
  rw [card_image_of_injOn inj] at cap
  have four : T.card ≤ 4 := cap.trans (four_missing_pairs inside)
  have mass : (∑ B ∈ blocks, heavy B) = 36 := by
    calc
      _ = ∑ B ∈ blocks, ∑ a : Fin 6, (if Sum.inl a ∈ B then 1 else 0 : ℕ) := by
        apply sum_congr rfl; intro B _; rw [← sum_filter]; simp [heavy]
      _ = ∑ a : Fin 6, (blocks.filter fun B => Sum.inl a ∈ B).card := by rw [sum_comm]; simp
      _ = 36 := by simp [grade]
  have weighted := sum_congr (s₁ := blocks) rfl (fun B hb =>
    show heavy B = 2 * (if heavy B = 2 then 1 else 0) + (if heavy B = 1 then 1 else 0) by
      rcases shape B hb with hh|hh|hh <;> simp [hh.1])
  have total := sum_congr (s₁ := blocks) rfl (fun B hb =>
    show (1 : ℕ) = (if heavy B = 2 then 1 else 0) + (if heavy B = 1 then 1 else 0) +
      (if heavy B = 0 then 1 else 0) by
      rcases shape B hb with hh|hh|hh <;> simp [hh.1])
  simp only [sum_add_distrib, ← mul_sum] at weighted
  simp only [sum_add_distrib] at total
  simp [mass] at weighted
  simp [size] at total
  exact ⟨four,by omega,by omega⟩




end PlaneTen.A5

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R1
open PlaneTen.A5
open scoped Classical

/-- No two-heavy block: all 36 exterior incidences on heavy rows are in triangles,
and the residual medium-row graph decomposes into 56 four-cliques. -/
def H1 : Prop :=
  ¬ ∃ (A : Supports) (blocks : Finset (Finset Row)),
    InteriorDesign A ∧ ExteriorPartition A blocks ∧ GraphExtension A blocks ∧
    (blocks.filter fun B => heavy B = 2).card = 0 ∧
    (blocks.filter fun B => heavy B = 1).card = 36 ∧
    (blocks.filter fun B => heavy B = 0).card = 56

/-- One to four two-heavy blocks. Their number fixes both other block counts. -/
def H2 : Prop :=
  ¬ ∃ (A : Supports) (blocks : Finset (Finset Row)) (t : ℕ),
    InteriorDesign A ∧ ExteriorPartition A blocks ∧ GraphExtension A blocks ∧
    1 ≤ t ∧ t ≤ 4 ∧ (blocks.filter fun B => heavy B = 2).card = t ∧
    2*t + (blocks.filter fun B => heavy B = 1).card = 36 ∧
    (blocks.filter fun B => heavy B = 0).card = 56+t

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2.H2 := by
  intro zero positive
  apply registered_exclusion_iff_graph_extension.mpr
  rintro ⟨A,blocks,interior,partition,full⟩
  obtain ⟨cap,triangles,fours⟩ := block_census interior partition
  by_cases h : (blocks.filter fun B => heavy B = 2).card = 0
  · exact zero ⟨A,blocks,interior,partition,full,h,by omega,by omega⟩
  · exact positive ⟨A,blocks,_,interior,partition,full,by omega,cap,rfl,triangles,fours⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R1
