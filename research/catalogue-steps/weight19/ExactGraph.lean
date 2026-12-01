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

abbrev Family := Fin 68 → Interior × Finset (Finset Row)
abbrev RowCoordinates := Row ⊕ Fin 68
abbrev PointCoordinates (blocks : Finset (Finset Row)) := Interior ⊕ ↥blocks

/-- A light line is encoded by one inside center and ten exterior block names. -/
def evaluate (A : Supports) {blocks : Finset (Finset Row)} (L : Family) :
    RowCoordinates → PointCoordinates blocks → Bool
  | .inl r, .inl i => decide (i ∈ A r)
  | .inl r, .inr B => decide (r ∈ B.val)
  | .inr c, .inl i => decide (i = (L c).1)
  | .inr c, .inr B => decide (B.val ∈ (L c).2)

def TenSets (blocks : Finset (Finset Row)) (L : Family) : Prop :=
  ∀ c, (L c).2 ⊆ blocks ∧ (L c).2.card = 10

def InteriorLabels {blocks : Finset (Finset Row)} (pt : PointCoordinates blocks ≃ Point) :
    Finset Point := univ.image (fun i : Interior => pt (.inl i))

def rowMatrix {blocks : Finset (Finset Row)} (A : Supports) (L : Family)
    (rows : RowCoordinates ≃ Point) (pts : PointCoordinates blocks ≃ Point) :
    Point → Point → Bool := fun r p => evaluate A L (rows.symm r) (pts.symm p)

/-- The two bijections are coordinate identifications; each of the 12,321 matrix
entries is determined by the 43 interior supports, the exterior cliques and the
68 centered ten-sets. -/
def Encodes (A : Supports) (blocks : Finset (Finset Row)) (I : Point → Point → Bool)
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
def Plane (I : Point → Point → Bool) : Prop :=
  (∀ l, (univ.filter fun p => I l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => I l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true) ∧
  ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true

def Shape (I : Point → Point → Bool) (S : Finset Point) : Prop :=
  S.card = 19 ∧ (∀ l, sec I S l = 1 ∨ sec I S l = 3 ∨ sec I S l = 5) ∧
  ((univ.filter fun l => sec I S l = 1).card = 68 ∧
    (univ.filter fun l => sec I S l = 3).card = 37 ∧
    (univ.filter fun l => sec I S l = 5).card = 6) ∧
  ∀ p, pencil I S p 3 + 2*pencil I S p 5 = if p ∈ S then 9 else 4

/-- The light ten-sets complete the graph on exterior blocks: two disjoint
exterior blocks share a unique light line. The inside center groups partition
exactly those exterior blocks still needing a join to that center. -/
def LightGraph (A : Supports) (blocks : Finset (Finset Row)) (L : Family) : Prop :=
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

def FullExtension (A : Supports) (blocks : Finset (Finset Row)) : Prop :=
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

#print axioms registered_exclusion_iff
end PlaneTen.A5
