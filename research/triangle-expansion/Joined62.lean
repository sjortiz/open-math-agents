import PetersenOptimal

/-! Join the order-52 matching-covered template to the Petersen template along
one once-covered edge on each side. Edge slots remain in their original order. -/

namespace TriangleTransfer.Joined62

open OMA.S_arxiv_2504_19201
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev LVertex := Fin 52
abbrev RVertex := Fin 10
abbrev LEdge := Fin 78
abbrev REdge := Fin 15

def leftVertex (v : LVertex) : Fin 62 := ⟨v.val, by omega⟩
def rightVertex (v : RVertex) : Fin 62 := v.natAdd 52

def leftEdge (e : LEdge) : Fin 93 := ⟨e.val, by omega⟩
def rightEdge (e : REdge) : Fin 93 := e.natAdd 78

def pEnds : REdge → RVertex × RVertex :=
  ![(0, 5), (0, 8), (0, 9), (1, 4), (1, 7), (1, 9), (2, 3), (2, 6), (2, 9),
    (3, 7), (3, 8), (4, 6), (4, 8), (5, 6), (5, 7)]

def ends (e : Fin 93) : Fin 62 × Fin 62 :=
  if h : e.val < 78 then
    let a : LEdge := ⟨e.val, h⟩
    if a = 0 then (leftVertex (g52Ends 0).1, rightVertex (pEnds 8).1)
    else (leftVertex (g52Ends a).1, leftVertex (g52Ends a).2)
  else
    let a : REdge := ⟨e.val - 78, by omega⟩
    if a = 8 then (leftVertex (g52Ends 0).2, rightVertex (pEnds 8).2)
    else (rightVertex (pEnds a).1, rightVertex (pEnds a).2)

private def links (e : Fin 93) (x y : Fin 62) : Prop :=
  (x = (ends e).1 ∧ y = (ends e).2) ∨ (x = (ends e).2 ∧ y = (ends e).1)

def graph : Graph (Fin 62) (Fin 93) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink := links
  isLink_symm := by
    intro e _
    exact ⟨fun x y h => by unfold links at *; tauto⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ _ _ _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) h <;> unfold links at h <;> tauto
  edge_mem_iff_exists_isLink := by
    intro e
    exact ⟨fun _ => ⟨(ends e).1,(ends e).2,Or.inl ⟨rfl,rfl⟩⟩,fun _ => Set.mem_univ _⟩
  left_mem_of_isLink := by simp

def star (v : Fin 62) : Finset (Fin 93) :=
  univ.filter fun e => v = (ends e).1 ∨ v = (ends e).2

theorem incidence (v : Fin 62) : graph.incidenceSet v = (star v : Set (Fin 93)) := by
  ext e
  change (∃ y, links e v y) ↔ e ∈ star v
  simp only [star,mem_filter,mem_univ,true_and,links]
  constructor
  · rintro ⟨y,h | h⟩
    · exact Or.inl h.1
    · exact Or.inr h.1
  · rintro (h | h)
    · exact ⟨(ends e).2,Or.inl ⟨h,rfl⟩⟩
    · exact ⟨(ends e).1,Or.inr ⟨h,rfl⟩⟩

theorem no_loops : ∀ e : Fin 93, (ends e).1 ≠ (ends e).2 := by decide +kernel

theorem no_parallel : ∀ e f : Fin 93,
    s((ends e).1,(ends e).2) = s((ends f).1,(ends f).2) → e = f := by decide +kernel

theorem cubic_count : ∀ v : Fin 62, (star v).card = 3 := by decide +kernel

/-- The replaced G52 slot 0 and Petersen slot 8 are the only cross edges. -/
theorem left_edges : ∀ e : LEdge, ends (leftEdge e) =
    if e = 0 then (leftVertex (g52Ends 0).1,rightVertex (pEnds 8).1)
    else (leftVertex (g52Ends e).1,leftVertex (g52Ends e).2) := by decide +kernel

theorem right_edges : ∀ e : REdge, ends (rightEdge e) =
    if e = 8 then (leftVertex (g52Ends 0).2,rightVertex (pEnds 8).2)
    else (rightVertex (pEnds e).1,rightVertex (pEnds e).2) := by decide +kernel

/-- The associated simple graph uses the very same edge labels and endpoints. -/
def simpleGraph : SimpleGraph (Fin 62) :=
  SimpleGraph.fromEdgeSet (Set.range fun e : Fin 93 => s((ends e).1,(ends e).2))

theorem same_adjacency (x y : Fin 62) : graph.Adj x y ↔ simpleGraph.Adj x y := by
  rw [simpleGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨e,he⟩
    change links e x y at he
    have hn := no_loops e
    rcases he with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> subst x <;> subst y
    · exact ⟨⟨e,rfl⟩,hn⟩
    · exact ⟨⟨e,Sym2.eq_swap⟩,hn.symm⟩
  · rintro ⟨⟨e,h⟩,_⟩
    refine ⟨e,?_⟩
    change links e x y
    have h' := Sym2.mk_eq_mk_iff.mp
      (show s((ends e).1,(ends e).2) = s((x,y).1,(x,y).2) from h)
    rcases h' with h' | h'
    · exact Or.inl ⟨(congrArg Prod.fst h').symm,(congrArg Prod.snd h').symm⟩
    · exact Or.inr ⟨(congrArg Prod.snd h').symm,(congrArg Prod.fst h').symm⟩

private theorem edge_split : ∀ e : Fin 93,
    (∃ a : LEdge, leftEdge a = e) ∨ (∃ b : REdge, rightEdge b = e) := by decide +kernel

/-- Exactly the retained G52 and Petersen edges, plus the two cross edges. -/
theorem named_edge_set (x y : Fin 62) :
    simpleGraph.Adj x y ↔
      (∃ a : LEdge, a ≠ 0 ∧
        s(leftVertex (g52Ends a).1,leftVertex (g52Ends a).2) = s(x,y)) ∨
      (∃ b : REdge, b ≠ 8 ∧
        s(rightVertex (pEnds b).1,rightVertex (pEnds b).2) = s(x,y)) ∨
      s(leftVertex (g52Ends 0).1,rightVertex (pEnds 8).1) = s(x,y) ∨
      s(leftVertex (g52Ends 0).2,rightVertex (pEnds 8).2) = s(x,y) := by
  rw [simpleGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e,h⟩,_⟩
    obtain ⟨a,rfl⟩ | ⟨b,rfl⟩ := edge_split e
    · dsimp only at h
      rw [left_edges] at h
      by_cases he : a = 0
      · simp only [if_pos he] at h
        exact Or.inr (Or.inr (Or.inl h))
      · simp only [if_neg he] at h
        exact Or.inl ⟨a,he,h⟩
    · dsimp only at h
      rw [right_edges] at h
      by_cases he : b = 8
      · simp only [if_pos he] at h
        exact Or.inr (Or.inr (Or.inr h))
      · simp only [if_neg he] at h
        exact Or.inr (Or.inl ⟨b,he,h⟩)
  · intro h
    have h' : ∃ e : Fin 93, s((ends e).1,(ends e).2) = s(x,y) := by
      rcases h with ⟨a,ha,he⟩ | ⟨b,hb,he⟩ | he | he
      · exact ⟨leftEdge a,by simpa only [left_edges,if_neg ha] using he⟩
      · exact ⟨rightEdge b,by simpa only [right_edges,if_neg hb] using he⟩
      · exact ⟨leftEdge 0,by simpa [left_edges] using he⟩
      · exact ⟨rightEdge 8,by simpa [right_edges] using he⟩
    obtain ⟨e,he⟩ := h'
    refine ⟨⟨e,he⟩,?_⟩
    intro eq
    subst y
    exact no_loops e (Sym2.mk_isDiag_iff.mp (he.symm ▸ Sym2.mk_isDiag_iff.mpr rfl))

private def gMask : Fin 4 → ℕ :=
  ![11833955095130546768138, 24948672062307539477025, 265448827756378414666260, 290444719697741950227650]

-- Row zero of the Petersen certificate uses vertex 0 as the only defect.
private def pMask : Fin 4 → ℕ := ![655,3345,12372,18530]

theorem marked_alignment : ∀ i : Fin 4,
    (gMask i).testBit 0 = (i == 1) ∧ (pMask i).testBit 8 = (i == 1) := by decide +kernel

/-- At each replaced slot use the common color of the two original marked edges. -/
def use (i : Fin 4) (e : Fin 93) : Bool :=
  if e.val < 78 then (gMask i).testBit e.val else (pMask i).testBit (e.val - 78)

def parity (i : Fin 4) : Set (Fin 93) := {e | use i e = true}

private theorem parity_count (i : Fin 4) (v : Fin 62) :
    degreeIn graph (parity i) v = ((star v).filter fun e => use i e = true).card := by
  unfold degreeIn
  rw [incidence]
  have ht : (star v : Set (Fin 93)) ∩ parity i =
      ↑((star v).filter fun e => use i e = true) := by
    ext e
    simp [parity]
  rw [ht,Set.ncard_coe_finset]

theorem degree_table : ∀ (i : Fin 4) (v : Fin 62),
    ((star v).filter fun e => use i e = true).card = if i = 0 ∧ v = 52 then 3 else 1 := by
  decide +kernel

theorem multiplicity_table : ∀ e : Fin 93, (∃ i, use i e = true) ∧
    (univ.filter fun i => use i e = true).card ≤ 2 := by decide +kernel

/-- Four explicit registered parity sets with exactly one defective vertex. -/
theorem parity_certificate : IsParityCover graph parity ∧
    {v : Fin 62 | ∃ i, degreeIn graph (parity i) v = 3} = ({52} : Set (Fin 62)) := by
  refine ⟨⟨fun _ _ _ => Set.mem_univ _, ?_, ?_⟩, ?_⟩
  · intro i v _
    rw [parity_count,degree_table]
    split <;> decide
  · intro e _
    obtain ⟨⟨i,hi⟩,hb⟩ := multiplicity_table e
    refine ⟨⟨i,hi⟩,?_⟩
    have hEq : {i : Fin 4 | e ∈ parity i} = ↑(univ.filter fun i => use i e = true) := by
      ext j
      simp [parity]
    rwa [hEq,Set.ncard_coe_finset]
  · ext v
    constructor
    · rintro ⟨i,hi⟩
      rw [parity_count,degree_table] at hi
      split at hi
      · exact (by assumption : i = 0 ∧ v = 52).2
      · contradiction
    · intro hv
      have hv' : v = 52 := hv
      exact ⟨0,by rw [parity_count,degree_table]; simp [hv']⟩

theorem expansion_bound : ExpansionBound graph := by
  refine ⟨parity,parity_certificate.1,?_⟩
  rw [parity_certificate.2,Set.ncard_singleton]
  change 10 * 1 ≤ (Set.univ : Set (Fin 62)).ncard
  simp

/-- The unreplaced Petersen coordinates use the very same ordered endpoints
as the archived registered-multigraph instance. -/
theorem pEnds_identification (e : REdge) (x y : RVertex) :
    petGraph.IsLink e x y ↔
      (x = (pEnds e).1 ∧ y = (pEnds e).2) ∨ (x = (pEnds e).2 ∧ y = (pEnds e).1) := Iff.rfl

private def rightCount (e : Fin 93) : ℕ :=
  (univ.filter fun v : RVertex => e ∈ star (rightVertex v)).card

private theorem right_count_table : ∀ e : Fin 93,
    rightCount e = (if e = leftEdge 0 then 1 else 0) +
      (if e = rightEdge 8 then 1 else 0) +
      2 * (if 78 ≤ e.val ∧ e ≠ rightEdge 8 then 1 else 0) := by decide +kernel

private theorem right_degree_sum (F : Finset (Fin 93)) :
    (∑ v : RVertex, ((star (rightVertex v)) ∩ F).card) =
      ∑ e ∈ F, rightCount e := by
  classical
  have hfilter (v : RVertex) :
      (star (rightVertex v)) ∩ F = F.filter (· ∈ star (rightVertex v)) := by
    ext e
    simp [and_comm]
  simp only [hfilter,card_filter,rightCount]
  exact sum_comm

/-- A matching covering all ten Petersen-side vertices uses both cut edges or neither. -/
theorem petersen_cut_agreement (F : Finset (Fin 93))
    (one : ∀ v : RVertex, ((star (rightVertex v)) ∩ F).card = 1) :
    leftEdge 0 ∈ F ↔ rightEdge 8 ∈ F := by
  have h := right_degree_sum F
  simp only [one,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one] at h
  simp only [right_count_table,sum_add_distrib,← mul_sum] at h
  simp only [sum_ite_eq'] at h
  by_cases h0 : leftEdge 0 ∈ F <;> by_cases h8 : rightEdge 8 ∈ F <;> simp_all <;> omega

private def liftLocal (v : RVertex) (e : REdge) : Fin 93 :=
  if e = 8 ∧ v = 2 then leftEdge 0 else rightEdge e

private theorem lift_injective (v : RVertex) : Function.Injective (liftLocal v) := by
  have h : ∀ (w : RVertex) (a b : REdge), liftLocal w a = liftLocal w b → a = b := by decide +kernel
  exact h v

private theorem star_right : ∀ v : RVertex,
    star (rightVertex v) = (petersenStar v).image (liftLocal v) := by decide +kernel

private def restrict (F : Finset (Fin 93)) : Finset REdge :=
  univ.filter (fun e => if e = 8 then leftEdge 0 ∈ F else rightEdge e ∈ F)

private theorem restrict_mem {F : Finset (Fin 93)} (h : leftEdge 0 ∈ F ↔ rightEdge 8 ∈ F)
    (v : RVertex) (e : REdge) :
    e ∈ restrict F ↔ liftLocal v e ∈ F := by
  by_cases he : e = 8
  · subst e
    by_cases hv : v = 2
    · simp [restrict,liftLocal,hv]
    · simpa [restrict,liftLocal,hv] using h
  · simp [restrict,liftLocal,he]

private theorem restrict_degree (F : Finset (Fin 93))
    (h : leftEdge 0 ∈ F ↔ rightEdge 8 ∈ F) (v : RVertex) :
    ((petersenStar v) ∩ restrict F).card = ((star (rightVertex v)) ∩ F).card := by
  have eq : (((petersenStar v) ∩ restrict F).image (liftLocal v)) = (star (rightVertex v)) ∩ F := by
    rw [star_right]
    ext k
    simp only [mem_image,mem_inter]
    constructor
    · rintro ⟨e,⟨he,hf⟩,rfl⟩
      exact ⟨⟨e,he,rfl⟩,(restrict_mem h v e).mp hf⟩
    · rintro ⟨⟨e,he,rfl⟩,hf⟩
      exact ⟨e,⟨he,(restrict_mem h v e).mpr hf⟩,rfl⟩
  rw [← eq,card_image_of_injective _ (lift_injective v)]

/-- Every registered parity cover has a defect, by the finite Petersen cut. -/
theorem positive_expansion (J : Fin 4 → Set (Fin 93)) (h : IsParityCover graph J) :
    0 < {v : Fin 62 | ∃ i, degreeIn graph (J i) v = 3}.ncard := by
  classical
  apply (Set.ncard_pos (Set.toFinite _)).mpr
  by_contra hnone
  let F (i : Fin 4) := (J i).toFinset
  have deg (i : Fin 4) (v : Fin 62) :
      degreeIn graph (J i) v = ((star v) ∩ F i).card := by
    unfold degreeIn
    rw [incidence]
    have eq : (star v : Set (Fin 93)) ∩ J i = ↑((star v) ∩ F i) := by
      ext e
      simp [F]
    rw [eq,Set.ncard_coe_finset]
  have one (i : Fin 4) (v : Fin 62) : ((star v) ∩ F i).card = 1 := by
    have odd := h.2.1 i v (Set.mem_univ _)
    have ht : degreeIn graph (J i) v ≠ 3 := fun eq => hnone ⟨v,i,eq⟩
    have hb := (card_le_card (inter_subset_left : star v ∩ F i ⊆ star v)).trans_eq (cubic_count v)
    rw [deg] at odd ht
    obtain ⟨k,hk⟩ := odd
    omega
  let P (i : Fin 4) := restrict (F i)
  have agree (i : Fin 4) : leftEdge 0 ∈ F i ↔ rightEdge 8 ∈ F i :=
    petersen_cut_agreement (F i) (fun v => one i (rightVertex v))
  have pone (i : Fin 4) (v : RVertex) : ((petersenStar v) ∩ P i).card = 1 :=
    (restrict_degree (F i) (agree i) v).trans (one i (rightVertex v))
  obtain ⟨e,he⟩ := petersen_four_miss P pone
  let f := if e = 8 then leftEdge 0 else rightEdge e
  obtain ⟨i,hi⟩ := (h.2.2 f (Set.mem_univ _)).1
  apply he i
  have hmem : f ∈ F i := (J i).mem_toFinset.mpr hi
  by_cases eq : e = 8 <;> simpa [P,restrict,f,eq] using hmem

/-- On the joined graph the minimum number of defects in a parity cover is exactly one. -/
theorem exactly_one :
    (∀ J, IsParityCover graph J →
      0 < {v : Fin 62 | ∃ i, degreeIn graph (J i) v = 3}.ncard) ∧
    ∃ J, IsParityCover graph J ∧ {v : Fin 62 | ∃ i, degreeIn graph (J i) v = 3}.ncard = 1 :=
  ⟨positive_expansion,parity,parity_certificate.1,by rw [parity_certificate.2,Set.ncard_singleton]⟩

private def cut (S : Set (Fin 62)) : Set (Fin 93) :=
  {e | ∃ x ∈ S, ∃ y ∉ S, graph.IsLink e x y}

private theorem shore_degree_sum (T : Finset (Fin 62)) (F : Finset (Fin 93)) :
    (∑ v ∈ T, ((star v) ∩ F).card) =
      ∑ e ∈ F, (T.filter fun v => e ∈ star v).card := by
  classical
  have hfilter (v : Fin 62) : star v ∩ F = F.filter (· ∈ star v) := by
    ext e
    simp [and_comm]
  simp only [hfilter,card_filter]
  exact sum_comm

private theorem cut_incidence_odd (T : Finset (Fin 62)) (e : Fin 93) :
    Odd ((T.filter fun v => e ∈ star v).card) ↔ e ∈ cut (↑T : Set (Fin 62)) := by
  classical
  let a := (ends e).1
  let b := (ends e).2
  have ne : a ≠ b := no_loops e
  have eq : (T.filter fun v => e ∈ star v) =
      ({a,b} : Finset (Fin 62)).filter (· ∈ T) := by
    ext v
    simp [star,a,b,and_comm]
  rw [eq,filter_insert,filter_singleton]
  have hc : e ∈ cut (↑T : Set (Fin 62)) ↔ (a ∈ T ∧ b ∉ T) ∨ (b ∈ T ∧ a ∉ T) := by
    simp only [cut, graph, links, Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨x,hx,y,hy,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact Or.inl ⟨hx,hy⟩
      · exact Or.inr ⟨hx,hy⟩
    · rintro (⟨ha,hb⟩ | ⟨hb,ha⟩)
      · exact ⟨a,ha,b,hb,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨b,hb,a,ha,Or.inr ⟨rfl,rfl⟩⟩
  rw [hc]
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp [ha,hb,ne]

/-- Local odd degrees force the number of selected cut edges to have the
same parity as the size of the shore. -/
theorem parity_cut (J : Fin 4 → Set (Fin 93)) (h : IsParityCover graph J)
    (i : Fin 4) (S : Set (Fin 62)) :
    Odd ((cut S ∩ J i).ncard) ↔ Odd S.ncard := by
  classical
  let T := S.toFinset
  let F := (J i).toFinset
  have ht : ∀ v ∈ T, Odd ((star v ∩ F).card) := by
    intro v _
    have hv := h.2.1 i v (Set.mem_univ _)
    unfold degreeIn at hv
    rw [incidence] at hv
    have eq : (star v : Set (Fin 93)) ∩ J i = ↑(star v ∩ F) := by
      ext e
      simp [F]
    rwa [eq,Set.ncard_coe_finset] at hv
  have htt : T.filter (fun v => Odd ((star v ∩ F).card)) = T := by
    ext v
    simp only [mem_filter,and_iff_left_iff_imp]
    exact ht v
  have hS : (F.filter fun e => Odd ((T.filter fun v => e ∈ star v).card)) =
      (cut S ∩ J i).toFinset := by
    ext e
    have hc := cut_incidence_odd T e
    have hSet : (↑T : Set (Fin 62)) = S := by ext; simp [T]
    rw [hSet] at hc
    simp [F,hc,and_comm]
  calc
    Odd ((cut S ∩ J i).ncard) ↔ Odd (∑ e ∈ F, (T.filter fun v => e ∈ star v).card) := by
      rw [odd_sum_iff_odd_card_odd,hS,Set.ncard_eq_toFinset_card']
    _ ↔ Odd (∑ v ∈ T, ((star v) ∩ F).card) := by rw [shore_degree_sum]
    _ ↔ Odd S.ncard := by
      rw [odd_sum_iff_odd_card_odd,htt,Set.ncard_eq_toFinset_card']

/-- The exhibited graph meets the registered bridgelessness condition. -/
theorem bridgeless : Bridgeless graph := by
  classical
  intro S hS
  have hs : (cut S).ncard = 1 := hS
  obtain ⟨e,he⟩ := Set.ncard_eq_one.mp hs
  let J := parity
  have hJ : IsParityCover graph J := parity_certificate.1
  obtain ⟨⟨i,hi⟩,hu⟩ := hJ.2.2 e (Set.mem_univ _)
  have eq (k : Fin 4) : cut S ∩ J k = if e ∈ J k then {e} else ∅ := by
    rw [he]
    by_cases hmem : e ∈ J k <;> simp [hmem]
  have oddShore : Odd S.ncard := by
    apply (parity_cut J hJ i S).mp
    rw [eq,if_pos hi,Set.ncard_singleton]
    decide
  have hall : ∀ k, e ∈ J k := by
    intro k
    by_contra hn
    have hh := (parity_cut J hJ k S).mpr oddShore
    rw [eq,if_neg hn,Set.ncard_empty] at hh
    exact (by decide : ¬ Odd (0 : ℕ)) hh
  have hu' : {i : Fin 4 | e ∈ J i} = Set.univ := Set.eq_univ_of_forall hall
  rw [hu'] at hu
  simp at hu

/-- The four internal stars of a diamond inserted into an edge. Slots zero and
one are the two replacement edges to the old endpoints. Slot six joins the two
nonterminal internal vertices. -/
def diamondStar : Fin 4 → Finset (Fin 7) :=
  ![{0,2,3},{1,4,5},{2,4,6},{3,5,6}]

private def earlierInactive (active : Fin 4 → Bool) (i : Fin 4) : ℕ :=
  (univ.filter fun j => j < i ∧ active j = false).card

def diamondUse (active : Fin 4 → Bool) (i : Fin 4) (e : Fin 7) : Bool :=
  if active i then decide (e = 0 ∨ e = 1 ∨ e = 6)
  else if earlierInactive active i = 0 then decide (e = 2 ∨ e = 5)
  else decide (e = 3 ∨ e = 4)

/-- The local certificate for repeated four-vertex insertions. The old
multiplicity at each terminal is preserved, every new vertex has degree one
in each set, and all seven gadget edges are covered once or twice. -/
theorem diamond_certificate : ∀ (active : Fin 4 → Bool),
    (∃ i, active i = true) → (univ.filter fun i => active i = true).card ≤ 2 →
    (∀ i, diamondUse active i 0 = active i ∧ diamondUse active i 1 = active i) ∧
    (∀ i v, ((diamondStar v).filter fun e => diamondUse active i e = true).card = 1) ∧
    (∀ e, (∃ i, diamondUse active i e = true) ∧
      (univ.filter fun i => diamondUse active i e = true).card ≤ 2) := by decide +kernel

#print axioms left_edges
#print axioms right_edges
#print axioms no_loops
#print axioms no_parallel
#print axioms same_adjacency
#print axioms named_edge_set
#print axioms parity_certificate
#print axioms expansion_bound
#print axioms pEnds_identification
#print axioms petersen_cut_agreement
#print axioms exactly_one
#print axioms bridgeless
#print axioms diamond_certificate

end TriangleTransfer.Joined62
