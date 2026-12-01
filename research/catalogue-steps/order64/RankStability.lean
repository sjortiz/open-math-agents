import RegisteredLone
import Mathlib.Tactic

/-! Local equality cases of the weighted order-61 lone-incidence bound. -/

namespace Erdos151RankStability

open Finset SimpleGraph Erdos151LoneCount
open scoped BigOperators Classical

abbrev V := Fin 61

noncomputable def loneInto (G : SimpleGraph V) (I : Finset V) (x : V) : ℕ :=
  (I.filter (Lone G x)).card

noncomputable def overlapExcess (G : SimpleGraph V) (I : Finset V) : ℕ :=
  ∑ x : V, (loneInto G I x - 2)

noncomputable def loneDeficit (G : SimpleGraph V) (I : Finset V) : ℕ :=
  ∑ x ∈ I, (6 - loneInto G univ x)

private theorem attachment {G : SimpleGraph V} {I : Finset V} (hi : I.card = 9)
    (hind : G.IsIndepSet I) (hα : G.indepNum = 9) {j : V} (hj : j ∉ I) :
    ∃ y ∈ I, G.Adj j y := by
  by_contra! no
  have hjind : G.IsIndepSet ((insert j I : Finset V) : Set V) := by
    rw [← isClique_compl, coe_insert, isClique_insert]
    exact ⟨(isClique_compl G).mpr hind, fun y hy hne => ⟨hne,no y hy⟩⟩
  have hc := hjind.card_le_indepNum
  rw [card_insert_of_notMem hj, hi, hα] at hc
  omega

private theorem loneDeficit_zero {G : SimpleGraph V} {I : Finset V}
    (cap : ∀ v, loneInto G univ v ≤ 6) (he : loneDeficit G I = 0) :
    ∀ v ∈ I, loneInto G univ v = 6 := by
  intro v hv
  have hterm : 6 - loneInto G univ v ≤ loneDeficit G I :=
    single_le_sum (fun x _ => Nat.zero_le (6 - loneInto G univ x)) hv
  have := cap v
  omega

private theorem overlap_bound {G : SimpleGraph V} {I : Finset V} {v : V} :
    loneInto G I v - 2 ≤ overlapExcess G I :=
  single_le_sum (fun x _ => Nat.zero_le (loneInto G I x - 2)) (mem_univ v)

private theorem unique_spike {G : SimpleGraph V} {I : Finset V} {v : V}
    (he : overlapExcess G I ≤ loneInto G I v - 2) :
    ∀ x, x ≠ v → loneInto G I x ≤ 2 := by
  intro x hx
  have hv : v ∈ (univ : Finset V) := mem_univ _
  have hs := sum_erase_add (univ : Finset V) (fun y => loneInto G I y - 2) hv
  have hb : loneInto G I x - 2 ≤ ∑ y ∈ (univ : Finset V).erase v, (loneInto G I y - 2) :=
    single_le_sum (fun y _ => Nat.zero_le (loneInto G I y - 2)) (mem_erase.mpr ⟨hx,mem_univ _⟩)
  change _ + _ = overlapExcess G I at hs
  omega

private theorem rowSlack_lower {V : Type} [Fintype V] {G : SimpleGraph V} {I F : Finset V} {D : ℕ}
    (dg : ∀ v, G.degree v ≤ D) (sub : I ⊆ F) (hi : I.card = 9) (hf : F.card = 12) :
    3 * (12-D) ≤ rowSlack G 12 F I := by
  have hc : (F \ I).card = 3 := by rw [card_sdiff_of_subset sub,hi,hf]
  calc
    _ = ∑ _j ∈ F \ I, (12-D) := by simp [hc]
    _ ≤ _ := by
      unfold rowSlack
      apply sum_le_sum
      intro j _
      rw [← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
      have h := dg j
      omega

/-- Degree caps spend three units of the slack per unit of degree deficit.
This rules out ambient maximum degree at most ten and sharply restricts
the branch of ambient maximum degree eleven. -/
theorem degree_and_overlap_budget (G : SimpleGraph V)
    (h4 : G.CliqueFree 4) (bad : 48 < G.cliqueTransversalNumber)
    (cap : ∀ v, loneInto G univ v ≤ 6) (hα : G.indepNum = 9)
    (I : Finset V) (hi : I.card = 9) (hind : G.IsIndepSet I)
    (D : ℕ) (dg : ∀ v, G.degree v ≤ D) :
    3 * (12-D) + overlapExcess G I + loneDeficit G I ≤ 4 := by
  obtain ⟨F,hsub,hF,_,h⟩ := RegisteredLone.free_twelve_extension G h4 bad cap hα I hi hind
  change rowSlack G 12 F I + overlapExcess G I + loneDeficit G I ≤ 4 at h
  have hb := rowSlack_lower dg hsub hi hF
  omega

theorem degree_at_least_eleven (G : SimpleGraph V)
    (h4 : G.CliqueFree 4) (bad : 48 < G.cliqueTransversalNumber)
    (cap : ∀ v, loneInto G univ v ≤ 6) (hα : G.indepNum = 9) :
    ∃ v, 11 ≤ G.degree v := by
  by_contra! h
  obtain ⟨I,hI⟩ := G.maximumIndepSet_exists
  have hi := (G.maximumIndepSet_card_eq_indepNum I hI).trans hα
  have dg : ∀ v, G.degree v ≤ 10 := fun v => by have := h v; omega
  have hb := degree_and_overlap_budget G h4 bad cap hα I hi hI.isIndepSet 10 dg
  omega

private theorem rowSlack_pointwise {V : Type} [Fintype V] {G : SimpleGraph V}
    {I F : Finset V} {D : ℕ} (dg : ∀ v, G.degree v ≤ D)
    (hsame : rowSlack G 12 F I = 3*(12-D)) (hsub : I ⊆ F) (hi : I.card = 9) (hF : F.card = 12)
    (j : V) (hjF : j ∈ F) (hjI : j ∉ I) :
      (12-(univ.filter (G.Adj j)).card) + ((F.filter (G.Adj j)).card-1)  = 12-D := by
  have hj : j ∈ F \ I := mem_sdiff.mpr ⟨hjF,hjI⟩
  have hc : (F \ I).card = 3 := by rw [card_sdiff_of_subset hsub,hi,hF]
  let a (k : V) := (12-(univ.filter (G.Adj k)).card) + ((F.filter (G.Adj k)).card-1)
  have hl (k : V) : 12-D ≤ a k := by
    dsimp [a]
    rw [← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
    have h := dg k
    omega
  have hs := sum_erase_add (F \ I) a hj
  have b := sum_le_sum (s := (F \ I).erase j) (fun k _ => hl k)
  rw [sum_const, smul_eq_mul, card_erase_of_mem hj, hc] at b
  have hsum : (∑ k ∈ F \ I, a k) = rowSlack G 12 F I := rfl
  rw [hsum] at hs
  have lj := hl j
  have high : a j ≤ 12-D := by omega
  exact le_antisymm high lj

/-- If one vertex meets a maximum independent set by sufficiently many lone edges,
every added vertex must attain the relevant ambient cap and attach to exactly one
vertex of the independent set. All other lone overlaps are at most two. -/
theorem saturated_extension (G : SimpleGraph V)
    (h4 : G.CliqueFree 4) (bad : 48 < G.cliqueTransversalNumber)
    (cap : ∀ v, loneInto G univ v ≤ 6) (hα : G.indepNum = 9)
    (I : Finset V) (hi : I.card = 9) (hind : G.IsIndepSet I)
    (D : ℕ) (hD : D ≤ 12) (dg : ∀ v, G.degree v ≤ D) (v : V)
    (spike : 4 ≤ 3*(12-D) + (loneInto G I v-2)) :
    ∃ F : Finset V, I ⊆ F ∧ F.card = 12 ∧ G.IsCliqueTransversal Fᶜ ∧
      (∀ x ∈ I, loneInto G univ x = 6) ∧
      (∀ x, x ≠ v → loneInto G I x ≤ 2) ∧
      (∀ j ∈ F \ I, G.degree j = D ∧ ∃! i : V, i ∈ F ∧ G.Adj j i) ∧
      (∀ j ∈ F \ I, ∃ i ∈ I, G.Adj j i) := by
  obtain ⟨F,hsub,hF,htrans,h⟩ := RegisteredLone.free_twelve_extension G h4 bad cap hα I hi hind
  change rowSlack G 12 F I + overlapExcess G I + loneDeficit G I ≤ 4 at h
  have hrow := rowSlack_lower dg hsub hi hF
  have hv : loneInto G I v - 2 ≤ overlapExcess G I := overlap_bound
  have hdef : loneDeficit G I = 0 := by omega
  have hex : overlapExcess G I ≤ loneInto G I v - 2 := by omega
  have hsame : rowSlack G 12 F I = 3*(12-D) := by omega
  refine ⟨F,hsub,hF,htrans,loneDeficit_zero cap hdef,unique_spike hex,?_,?_⟩
  · intro j hj
    obtain ⟨i,hiI,hjI⟩ := attachment hi hind hα (mem_sdiff.mp hj).2
    have iF : i ∈ F := hsub hiI
    have memI : i ∈ F.filter (G.Adj j) := mem_filter.mpr ⟨iF,hjI⟩
    have one : 0 < (F.filter (G.Adj j)).card := card_pos.mpr ⟨i,memI⟩
    have eq := rowSlack_pointwise dg hsame hsub hi hF j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
    rw [← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree] at eq
    have dj := dg j
    have hdeg : G.degree j = D := by omega
    have heq : (F.filter (G.Adj j)).card = 1 := by omega
    obtain ⟨a,ha⟩ := card_eq_one.mp heq
    refine ⟨hdeg,⟨i,⟨iF,hjI⟩,?_⟩⟩
    intro y hy
    have hyF : y ∈ F.filter (G.Adj j) := mem_filter.mpr hy
    rw [ha,mem_singleton] at hyF memI
    exact hyF.trans memI.symm
  · intro j hj
    exact attachment hi hind hα (mem_sdiff.mp hj).2

/-- The ambient neighbors joined to the center by edges in triangles. -/
noncomputable def nonLoneLink (G : SimpleGraph V) (v : V) : Finset V :=
  G.neighborFinset v \ univ.filter (Lone G v)

private theorem link_subset (G : SimpleGraph V) (v : V) :
    nonLoneLink G v ⊆ G.neighborFinset v := sdiff_subset

/-- At ordinary maximum degree at most 11, the non-lone link of
every six-lone vertex has independence number at most two. -/
theorem nonLoneLink_no_independent_three (G : SimpleGraph V)
    (h4 : G.CliqueFree 4) (bad : 48 < G.cliqueTransversalNumber)
    (cap : ∀ v, loneInto G univ v ≤ 6) (hα : G.indepNum = 9)
    (dg : ∀ v, G.degree v ≤ 11) (v : V) (lv : loneInto G univ v = 6)
    (A : Finset V) (hA : A ⊆ nonLoneLink G v) (ha : A.card = 3) :
    ¬ G.IsIndepSet A := by
  intro hAi
  let L := univ.filter (Lone G v)
  have hl : L.card = 6 := lv
  have hL (u : V) (hu : u ∈ L) : Lone G v u := (mem_filter.mp hu).2
  have hadd (u : V) (hu : u ∈ A) : G.Adj v u :=
    (G.mem_neighborFinset _ _).mp (link_subset G v (hA hu))
  have hdis : Disjoint L A := Finset.disjoint_left.mpr
    (fun _ hx hy => (mem_sdiff.mp (hA hy)).2 hx)
  let I := L ∪ A
  have hi : I.card = 9 := by rw [show I = L ∪ A from rfl,card_union_of_disjoint hdis,hl,ha]
  have hI : G.IsIndepSet I := by
    intro x hx y hy ne edge
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact (hL x hx).2 ⟨y,(hL y hy).1,edge⟩
    · exact (hL x hx).2 ⟨y,hadd y hy,edge⟩
    · exact (hL y hy).2 ⟨x,hadd x hx,edge.symm⟩
    · exact hAi hx hy ne edge
  have le6 : 6 ≤ loneInto G I v := by
    rw [← hl]
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_union_left _ hx,hL x hx⟩
  have hh := degree_and_overlap_budget G h4 bad cap hα I hi hI 11 dg
  have hterm : loneInto G I v - 2 ≤ overlapExcess G I := overlap_bound
  omega

private theorem no_link_triangle {G : SimpleGraph V} (h4 : G.CliqueFree 4)
    {v : V} {T : Finset V} (hs : T ⊆ G.neighborFinset v) (hT : G.IsNClique 3 T) : False :=
  h4 _ (hT.insert (fun _w hw => (G.mem_neighborFinset _ _).mp (hs hw)))

/-- Every vertex in the non-lone link has at most two neighbors within that link. -/
theorem nonLoneLink_max_degree_two (G : SimpleGraph V)
    (h4 : G.CliqueFree 4) (bad : 48 < G.cliqueTransversalNumber)
    (cap : ∀ v, loneInto G univ v ≤ 6) (hα : G.indepNum = 9)
    (dg : ∀ v, G.degree v ≤ 11) (v : V) (lv : loneInto G univ v = 6)
    (w : V) (hw : w ∈ nonLoneLink G v) :
    ((nonLoneLink G v).filter (G.Adj w)).card ≤ 2 := by
  by_contra! h
  obtain ⟨A,hA,hcard⟩ := exists_subset_card_eq (show 3 ≤ ((nonLoneLink G v).filter
    (G.Adj w)).card by omega)
  have sub : A ⊆ nonLoneLink G v := hA.trans (filter_subset _ _)
  apply nonLoneLink_no_independent_three G h4 bad cap hα dg v lv A sub hcard
  intro x hx y hy ne edge
  have e : G.IsNClique 2 {x,y} := ⟨by simpa using (show x ≠ y → G.Adj x y from fun _ => edge),card_pair ne⟩
  have tri := e.insert (a := w) (by
    intro z hz
    rcases (by simpa using hz : z = x ∨ z = y) with rfl | rfl
    · exact (mem_filter.mp (hA hx)).2
    · exact (mem_filter.mp (hA hy)).2)
  apply no_link_triangle h4 (v := v) _ tri
  intro z hz
  rcases (by simpa using hz : z = w ∨ z = x ∨ z = y) with rfl | rfl | rfl
  · exact link_subset G v hw
  · exact link_subset G v (sub hx)
  · exact link_subset G v (sub hy)

/-- Every edge incident to a six-lone vertex lies in at most two triangles
through that vertex in the ambient degree-eleven branch. -/
theorem six_lone_book_bound (G : SimpleGraph V)
    (h4 : G.CliqueFree 4) (bad : 48 < G.cliqueTransversalNumber)
    (cap : ∀ v, loneInto G univ v ≤ 6) (hα : G.indepNum = 9)
    (dg : ∀ v, G.degree v ≤ 11) (v : V) (lv : loneInto G univ v = 6)
    (w : V) (edge : G.Adj v w) :
    (G.neighborFinset v ∩ G.neighborFinset w).card ≤ 2 := by
  by_contra! h
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (G.neighborFinset v ∩ G.neighborFinset w).card by omega)
  have vw : w ∈ nonLoneLink G v := mem_sdiff.mpr
    ⟨(G.mem_neighborFinset _ _).mpr edge, fun hl =>
      (mem_filter.mp hl).2.2 ⟨z,(G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1,
        (G.mem_neighborFinset _ _).mp (mem_inter.mp hz).2⟩⟩
  have sub : G.neighborFinset v ∩ G.neighborFinset w ⊆
      (nonLoneLink G v).filter (G.Adj w) := by
    intro a ha
    obtain ⟨hav,haw⟩ := mem_inter.mp ha
    have wa := (G.mem_neighborFinset _ _).mp haw
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hav, ?_⟩, wa⟩
    intro hl
    exact (mem_filter.mp hl).2.2 ⟨w,edge,wa.symm⟩
  have hb := (card_le_card sub).trans (nonLoneLink_max_degree_two G h4 bad cap hα dg v lv w vw)
  omega

/-- With ambient maximum degree at most eleven, every maximum independent set
contains at least eight vertices of full lone degree, each with book size at most two. -/
theorem eight_low_book_vertices (G : SimpleGraph V)
    (h4 : G.CliqueFree 4) (bad : 48 < G.cliqueTransversalNumber)
    (cap : ∀ v, loneInto G univ v ≤ 6) (hα : G.indepNum = 9)
    (dg : ∀ v, G.degree v ≤ 11)
    (I : Finset V) (hi : I.card = 9) (hind : G.IsIndepSet I) :
    8 ≤ (I.filter (fun v => loneInto G univ v = 6 ∧
      ∀ w, G.Adj v w → (G.neighborFinset v ∩ G.neighborFinset w).card ≤ 2)).card := by
  have hb := degree_and_overlap_budget G h4 bad cap hα I hi hind 11 dg
  have heq : I.filter (fun v => loneInto G univ v = 6 ∧
      ∀ w, G.Adj v w → (G.neighborFinset v ∩ G.neighborFinset w).card ≤ 2) =
      I.filter (fun v => loneInto G univ v = 6) := by
    ext v
    constructor
    · intro hv
      exact mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.1⟩
    · intro hv
      obtain ⟨hI,hl⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hI,hl,six_lone_book_bound G h4 bad cap hα dg v hl⟩
  rw [heq]
  have complement : (I.filter (fun v => loneInto G univ v ≠ 6)).card ≤ loneDeficit G I := by
    let B := I.filter (fun v => loneInto G univ v ≠ 6)
    change B.card ≤ _
    unfold loneDeficit
    calc
      _ = ∑ _x ∈ B, (1:ℕ) := by simp
      _ ≤ ∑ x ∈ B, (6 - loneInto G univ x) := by
        apply sum_le_sum
        intro x hx
        have := cap x
        have hh := (mem_filter.mp hx).2
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  let good := I.filter (fun v => loneInto G univ v = 6)
  let other := I.filter (fun v => loneInto G univ v ≠ 6)
  have union : good ∪ other = I := by
    ext v
    by_cases h : loneInto G univ v = 6 <;> simp [good,other,h]
  have dis : Disjoint good other := by
    apply Finset.disjoint_left.mpr
    intro v hv ho
    exact (mem_filter.mp ho).2 (mem_filter.mp hv).2
  have htotal := card_union_of_disjoint dis
  rw [union,hi] at htotal
  change other.card ≤ loneDeficit G I at complement
  change 8 ≤ good.card
  omega

/-- In the degree-eleven case the five-vertex non-lone link is two-regular.
It is triangle-free, so its only possible shape is a five-cycle. -/
theorem degree_eleven_link_profile (G : SimpleGraph V)
    (h4 : G.CliqueFree 4) (bad : 48 < G.cliqueTransversalNumber)
    (cap : ∀ v, loneInto G univ v ≤ 6) (hα : G.indepNum = 9)
    (dg : ∀ v, G.degree v ≤ 11) (v : V) (lv : loneInto G univ v = 6)
    (dv : G.degree v = 11) :
    (nonLoneLink G v).card = 5 ∧
      ∀ w ∈ nonLoneLink G v, ((nonLoneLink G v).filter (G.Adj w)).card = 2 := by
  let P := nonLoneLink G v
  have hsub : univ.filter (Lone G v) ⊆ G.neighborFinset v := by
    intro x hx
    exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2.1
  have hp : P.card = 5 := by
    change (G.neighborFinset v \ univ.filter (Lone G v)).card = 5
    rw [card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree, dv]
    change 11 - loneInto G univ v = 5
    omega
  refine ⟨hp,?_⟩
  intro w hw
  have high := nonLoneLink_max_degree_two G h4 bad cap hα dg v lv w hw
  let Q := (P.erase w).filter (fun z => ¬ G.Adj w z)
  have qc : Q.card ≤ 2 := by
    by_contra! many
    obtain ⟨A,ha,ac⟩ := exists_subset_card_eq (show 3 ≤ Q.card by omega)
    have sub : A ⊆ P := ha.trans ((filter_subset _ _).trans (erase_subset _ _))
    have cl : G.IsClique A := by
      intro x hx y hy ne
      by_contra nx
      have hxQ := mem_filter.mp (ha hx)
      have hyQ := mem_filter.mp (ha hy)
      have badset := nonLoneLink_no_independent_three G h4 bad cap hα dg v lv
        (insert w {x,y}) (by
          intro z hz
          rcases (by simpa using hz : z = w ∨ z = x ∨ z = y) with rfl | rfl | rfl
          · exact hw
          · exact sub hx
          · exact sub hy)
        (by
          rw [card_insert_of_notMem, card_pair ne]
          have xne := (mem_erase.mp hxQ.1).1
          have yne := (mem_erase.mp hyQ.1).1
          simp [xne.symm,yne.symm])
      apply badset
      rw [← G.isClique_compl,coe_insert,isClique_insert]
      constructor
      · apply (G.isClique_compl).mpr
        intro a hax b hbx hab ed
        change a ∈ ({x,y} : Finset V) at hax
        change b ∈ ({x,y} : Finset V) at hbx
        simp only [mem_insert,mem_singleton] at hax hbx
        rcases hax with rfl | rfl <;> rcases hbx with rfl | rfl
        · exact hab rfl
        · exact nx ed
        · exact nx ed.symm
        · exact hab rfl
      · intro z hz wz
        rcases (by simpa using hz : z = x ∨ z = y) with rfl | rfl
        · exact ⟨wz,hxQ.2⟩
        · exact ⟨wz,hyQ.2⟩
    exact no_link_triangle h4 (sub.trans (link_subset G v)) ⟨cl,ac⟩
  have eq : (P.erase w).filter (G.Adj w) = P.filter (G.Adj w) := by
    ext z
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  have both := card_filter_add_card_filter_not (s := P.erase w) (p := G.Adj w)
  rw [eq,card_erase_of_mem hw,hp] at both
  change (P.filter (G.Adj w)).card ≤ 2 at high
  change (P.filter (G.Adj w)).card = 2
  change _ + Q.card = 5 - 1 at both
  omega

#print axioms degree_and_overlap_budget
#print axioms degree_at_least_eleven
#print axioms saturated_extension
#print axioms nonLoneLink_no_independent_three
#print axioms degree_eleven_link_profile
#print axioms eight_low_book_vertices

end Erdos151RankStability
