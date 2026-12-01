import ExactGraph

/-! Recover all plane axioms from the uniform linear-space design. -/
namespace PlaneTen.A5
open Finset
open scoped Classical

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

#print axioms plane_from_pairs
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

#print axioms point_pairs_of_light_graph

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

#print axioms geometry_of_light_graph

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

#print axioms shape_of_light_graph


/-- Completion uses only residual graph constraints and ten-element sets. -/
def GraphExtension (A : Supports) (bs : Finset (Finset Row)) : Prop :=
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

#print axioms registered_exclusion_iff_graph_extension
end PlaneTen.A5
