import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1
import Mathlib

/-! Reduce orders 61–63 to two lone-degree regimes subject to a forbidden-neighborhood test.
An independent seven-set whose closed lone neighborhood leaves at least 41 vertices extends
to a free thirteen-set. A low-degree graph on those 41 vertices has an independent six-set
by a two-step incidence count and R(4,4) ≤ 18. An exchange argument guarantees an
independent eight-set in the whole graph. A separate two-step count gives an independent
five-set in any 29-vertex subset. We combine the exchange
bound with the independently registered incidence inequality of @nathanrblum-lab
(PR 36843, reducing PR 20460) to exclude maximum lone degree at most five. A full set of five lone neighbors
and three further independent neighbors incur an incidence excess of three.
Maximum lone degree six is also impossible at orders 62 and 63: a local one-for-two exchange retains five lone neighbors, whose incidence excess forbids the alternative nine-set. At order 61 equality in the local exchange count also excludes independence number eight.

Credit: @sjortiz. The private-neighbor exchange estimate is the classical Fajtlowicz bound. The small Ramsey lemmas below are adapted from @TheWaler (registered
RamseyNumbers.ramsey_number_four_five.R1, PR 2167). The free-pair criterion is from
@retrage (Erdos151 cliqueFree_four.R2.H2.R3.H3.R1, PR 56431).
-/

open SimpleGraph Finset
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1

def H1 : Prop :=
  ∀ n, n = 61 → Erdos151.H n = 13 →
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    let L := (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z))
    (∀ x, G.degree x ≤ 12) →
    (∃ I : Finset (Fin n), I.card = 8 ∧ G.IsIndepSet I) →
    (∀ I : Finset (Fin n), I.card = 8 → G.IsIndepSet I →
      n < (I ∪ I.biUnion L).card + 29) →
    (∀ I : Finset (Fin n), I.card = 7 → G.IsIndepSet I →
      n < (I ∪ I.biUnion L).card + 41) →
    (∃ x, (L x).card = 6) → (∀ x, (L x).card ≤ 6) →
    G.indepNum = 9 →
    (∃ I : Finset (Fin n), I.card = 9 ∧ G.IsIndepSet I ∧
      5 ≤ (I.filter (fun u => (L u).card = 6 ∧ G.degree u ≤ 11 ∧ ∀ y, G.Adj u y → (G.neighborFinset u ∩ G.neighborFinset y).card ≤ 2)).card) →
    (∀ I : Finset (Fin n), G.IsIndepSet I →
      2*n + 13*I.card + (12-G.indepNum) ≤ 192 + ∑ x ∈ I, (L x).card) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

def H2 : Prop :=
  ∀ n, 61 ≤ n → n < 64 → Erdos151.H n = 13 →
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    let L := (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z))
    (∀ x, G.degree x ≤ 12) →
    (∃ I : Finset (Fin n), I.card = 8 ∧ G.IsIndepSet I) →
    (∀ I : Finset (Fin n), I.card = 8 → G.IsIndepSet I →
      n < (I ∪ I.biUnion L).card + 29) →
    (∀ I : Finset (Fin n), I.card = 7 → G.IsIndepSet I →
      n < (I ∪ I.biUnion L).card + 41) →
    (∃ x, 7 ≤ (L x).card) →
    (∀ I : Finset (Fin n), G.IsIndepSet I →
      2*n + 13*I.card + (12-G.indepNum) ≤ 192 + ∑ x ∈ I, (L x).card) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

section Proof

-- With no triangle and no independent k-set, each vertex has fewer than k neighbours.
private lemma degree_lt {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  by_contra! h
  apply hc.mono h (G.neighborFinset v)
  refine ⟨?_, rfl⟩
  rw [G.coe_neighborFinset, G.isClique_compl]
  exact G.isIndepSet_neighborSet_of_triangleFree hG v

-- An independent k-set among non-neighbours extends to an independent (k+1)-set.
private lemma nonneighbors_lt {n k m r : ℕ} (hr : (∀ F : SimpleGraph (Fin m), ¬ (F.CliqueFree r ∧ Fᶜ.CliqueFree k)))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree r)
    (hc : Gᶜ.CliqueFree (k + 1)) (v : Fin n) : Gᶜ.degree v < m := by
  classical
  by_contra! h
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin m) (s := Gᶜ.neighborFinset v) (by simpa using h)
  have hv (i : Fin m) : Gᶜ.Adj v (f i) :=
    (Gᶜ.mem_neighborFinset v (f i)).mp (hf ⟨i, rfl⟩)
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  apply hr H
  refine ⟨CliqueFree.comap e.isContained hG, ?_⟩
  intro t ht
  have hs : Gᶜ.IsNClique k (t.map f) := by
    refine ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact ec.map_adj_iff.mpr (ht.isClique hi hj (fun he => hxy (congrArg f he)))
  apply hc _ (hs.insert (a := v) ?_)
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
  exact hv i

private lemma six_works : (∀ F : SimpleGraph (Fin 6), ¬ (F.CliqueFree 3 ∧ Fᶜ.CliqueFree 3)) := by
  classical
  rintro G ⟨hG, hc⟩
  have hd := degree_lt G hG hc 0
  have hdc := degree_lt Gᶜ hc (by simpa using hG : Gᶜᶜ.CliqueFree 3) 0
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega

private lemma nine_works : (∀ F : SimpleGraph (Fin 9), ¬ (F.CliqueFree 3 ∧ Fᶜ.CliqueFree 4)) := by
  classical
  rintro G ⟨hG, hc⟩
  have hdegree (v : Fin 9) : G.degree v = 3 := by
    have hd := degree_lt G hG hc v
    have hdc := nonneighbors_lt six_works G hG hc v
    rw [G.degree_compl, Fintype.card_fin] at hdc
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp [hdegree] at hsum
  omega

private lemma eighteen_works : (∀ F : SimpleGraph (Fin 18), ¬ (F.CliqueFree 4 ∧ Fᶜ.CliqueFree 4)) := by
  classical
  rintro G ⟨ht, hi⟩
  have nine : (∀ F : SimpleGraph (Fin 9), ¬ (F.CliqueFree 4 ∧ Fᶜ.CliqueFree 3)) := by
    rintro F ⟨hf,hc⟩
    exact nine_works Fᶜ ⟨hc,by simpa using hf⟩
  have lo := nonneighbors_lt nine G ht hi 0
  have hi' := nonneighbors_lt nine Gᶜ hi (by simpa using ht : Gᶜᶜ.CliqueFree 4) 0
  rw [G.degree_compl, Fintype.card_fin] at lo
  rw [Gᶜ.degree_compl, G.degree_compl, Fintype.card_fin] at hi'
  omega

private lemma map_clique {n m k : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (e : G ↪g H) {S : Finset (Fin n)} (hs : G.IsNClique k S) :
    H.IsNClique k (S.map e.toEmbedding) := by
  refine ⟨?_, (Finset.card_map _).trans hs.card_eq⟩
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
  exact e.map_adj_iff.mpr (hs.isClique hi hj (fun h => hxy (congrArg e h)))



variable {n : ℕ} (G : SimpleGraph (Fin n))

private theorem ramsey_tail (W : Finset (Fin n)) (h4 : G.CliqueFree 4) (hW : 18 ≤ W.card) :
    (fun (U : Finset (Fin n)) (q : ℕ) => ∃ T ⊆ U, T.card = q ∧ G.IsIndepSet T) W 4 := by
  classical
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 18) (s := W)
    (by simpa using hW)
  let F := G.comap e
  let emb : F ↪g G := SimpleGraph.Embedding.comap e G
  let embc : Fᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv emb
  have hf : F.CliqueFree 4 := fun Q hQ => h4 _ (map_clique emb hQ)
  have hn : ¬ Fᶜ.CliqueFree 4 := fun hc => eighteen_works F ⟨hf,hc⟩
  unfold CliqueFree at hn
  push Not at hn
  obtain ⟨T,hT⟩ := hn
  refine ⟨T.map e, ?_, (card_map _).trans hT.card_eq, ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact he ⟨i,rfl⟩
  · exact (SimpleGraph.isClique_compl G).mp (map_clique embc hT).isClique

private theorem free_pair {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n))
    (hs : G.IsIndepSet (S : Set (Fin n))) (ht : G.IsIndepSet (T : Set (Fin n)))
    (hedge : ∀ a ∈ S, ∀ b ∈ T, G.Adj a b → ∃ z, G.Adj a z ∧ G.Adj b z) :
    G.cliqueTransversalNumber ≤ n - (S ∪ T).card := by
  classical
  have cover : G.IsCliqueTransversal (S ∪ T)ᶜ := by
    intro K hK
    by_contra! bad
    have inside {w} (hw : w ∈ K) : w ∈ S ∨ w ∈ T :=
      mem_union.mp (by simpa only [mem_compl, not_not] using bad w hw)
    obtain ⟨maximal, size⟩ := hK
    have within (D : Finset (Fin n)) (ind : G.IsIndepSet (D : Set (Fin n)))
        {a b : Fin n} (ha : a ∈ K) (hb : b ∈ K) (had : a ∈ D) (hbd : b ∈ D) : a = b := by
      by_contra ne
      exact (ind had hbd ne) (maximal.prop ha hb ne)
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp size
    have ends : ∃ a ∈ K, ∃ b ∈ K, a ∈ S ∧ b ∈ T ∧ G.Adj a b := by
      rcases inside hx with xs | xt <;> rcases inside hy with ys | yt
      · exact False.elim (hxy (within S hs hx hy xs ys))
      · exact ⟨x, hx, y, hy, xs, yt, maximal.prop hx hy hxy⟩
      · exact ⟨y, hy, x, hx, ys, xt, maximal.prop hy hx hxy.symm⟩
      · exact False.elim (hxy (within T ht hx hy xt yt))
    obtain ⟨a, ha, b, hb, has, hbt, hab⟩ := ends
    have only_two {w} (hw : w ∈ K) : w = a ∨ w = b :=
      (inside hw).imp (within S hs hw ha · has) (within T ht hw hb · hbt)
    obtain ⟨z, haz, hbz⟩ := hedge a has b hbt hab
    have hcl : G.IsClique (↑(insert z K) : Set (Fin n)) := by
      rw [coe_insert, isClique_insert]
      refine ⟨maximal.prop, ?_⟩
      intro w hw _
      rcases only_two hw with rfl | rfl
      · exact haz.symm
      · exact hbz.symm
    have hzK := (maximal.le_of_ge hcl (subset_insert z K)) (mem_insert_self z K)
    rcases only_two hzK with rfl | rfl
    · exact G.irrefl haz
    · exact G.irrefl hbz
  have hτ : G.cliqueTransversalNumber ≤ ((S ∪ T)ᶜ).card := Nat.sInf_le ⟨_, cover, rfl⟩
  simpa only [card_compl, Fintype.card_fin] using hτ

private theorem forbidden_bound {d : ℕ} (h : ∀ v, ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card ≤ d)
    (A : Finset (Fin n)) : (A ∪ A.biUnion ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)))).card ≤ A.card * (d+1) := by
  have h1 := card_union_le A (A.biUnion ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z))))
  have h2 := card_biUnion_le (s := A) (t := (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)))
  have h3 := sum_le_sum (s := A) (fun v _ => h v)
  simp only [sum_const,smul_eq_mul] at h3
  rw [Nat.mul_add_one]
  omega

private theorem indep_union {A B : Finset (Fin n)} (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (hc : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : G.IsIndepSet (A ∪ B : Finset _) := by
  rintro x hx y hy hne hadj
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact ha hx hy hne hadj
  · exact hc x hx y hy hadj
  · exact hc y hy x hx hadj.symm
  · exact hb hx hy hne hadj

private theorem neighborhood_bound (x : Fin n) : G.cliqueTransversalNumber ≤ n-G.degree x := by
  classical
  let N := G.neighborFinset x
  have tr : G.IsCliqueTransversal Nᶜ := by
    intro K hK
    by_contra! fail
    have adj {z} (hz : z ∈ K) : G.Adj x z := (G.mem_neighborFinset _ _).mp (notMem_compl.mp (fail _ hz))
    have hc : G.IsClique (insert x K : Finset _) := by
      rw [coe_insert, isClique_insert]
      exact ⟨hK.1.1,fun _ hz _ => adj hz⟩
    have hx := hK.1.le_of_ge hc (subset_insert x K) (mem_insert_self x K)
    exact G.irrefl (adj hx)
  have h : G.cliqueTransversalNumber ≤ Nᶜ.card := Nat.sInf_le ⟨_,tr,rfl⟩
  simpa [N,card_compl] using h

private theorem independent_six (h4 : G.CliqueFree 4) (hdeg : ∀ v, G.degree v ≤ 12)
    (W : Finset (Fin n)) (hW : 41 ≤ W.card) :
    ∃ S ⊆ W, S.card = 6 ∧ G.IsIndepSet S := by
  classical
  obtain ⟨V,hVW,hV⟩ := exists_subset_card_eq hW
  suffices (fun (U : Finset (Fin n)) (q : ℕ) => ∃ T ⊆ U, T.card = q ∧ G.IsIndepSet T) V 6 from by
    obtain ⟨S,hS,hs,hi⟩ := this
    exact ⟨S,hS.trans hVW,hs,hi⟩
  by_contra nope
  let N (v : Fin n) := V.filter (G.Adj v)
  let B (v : Fin n) := insert v (N v)
  have hN (v) : N v ⊆ V := filter_subset _ _
  have self (v) : v ∉ N v := by simp [N]
  have dc (v) : (N v).card ≤ 12 := by
    exact (card_le_card (show N v ⊆ G.neighborFinset v from
      fun _ hx => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2)).trans (hdeg v)
  have sparse {v w : Fin n} (hv : v ∈ V) (hw : w ∈ V) (hne : v ≠ w) (na : ¬ G.Adj v w) :
      22 + (N v ∩ N w).card ≤ (N v).card + (N w).card := by
    have small : (V \ (B v ∪ B w)).card < 18 := by
      by_contra! large
      obtain ⟨T,ht,htc,ind⟩ := ramsey_tail G _ h4 large
      let A : Finset (Fin n) := {v,w}
      have hA : G.IsIndepSet A := by
        rw [← isClique_compl, show (A : Set _) = {v,w} by simp [A], isClique_pair]
        exact fun _ => ⟨hne,na⟩
      have ab : A ⊆ B v ∪ B w := by
        intro u hu
        rcases (by simpa [A] using hu : u = v ∨ u = w) with rfl|rfl <;> simp [B]
      have dis : Disjoint A T := Finset.disjoint_left.mpr (fun _ ha hT => (mem_sdiff.mp (ht hT)).2 (ab ha))
      have cross (a) (ha : a ∈ A) (b) (hb : b ∈ T) (he : G.Adj a b) : False := by
        have h := mem_sdiff.mp (ht hb)
        have hn : b ∈ N a := mem_filter.mpr ⟨h.1,he⟩
        apply h.2
        rcases (by simpa [A] using ha : a = v ∨ a = w) with rfl|rfl <;> simp [B,hn]
      apply nope
      refine ⟨A ∪ T,union_subset (insert_subset hv (singleton_subset_iff.mpr hw)) (ht.trans sdiff_subset), ?_,indep_union G hA ind cross⟩
      rw [card_union_of_disjoint dis,htc,show A.card = 2 from card_pair hne]
    have cN := card_union_add_card_inter (N v) (N w)
    have incl : B v ∪ B w ⊆ insert v (insert w (N v ∪ N w)) := by
      intro x hx
      simp only [B,mem_union,mem_insert] at *
      tauto
    have us := card_le_card incl
    have i1 := card_insert_le v (insert w (N v ∪ N w))
    have i2 := card_insert_le w (N v ∪ N w)
    have hd := le_card_sdiff (B v ∪ B w) V
    omega
  have dense {x y : Fin n} (adj : G.Adj x y) : (N x ∩ N y).card ≤ 5 := by
    by_contra! h
    obtain ⟨T,ht,hs⟩ := exists_subset_card_eq (show 6 ≤ (N x ∩ N y).card by omega)
    apply nope
    refine ⟨T,ht.trans (inter_subset_left.trans (hN x)),hs,?_⟩
    intro a ha b hb hab e
    obtain ⟨hxa,hya⟩ := mem_inter.mp (ht ha)
    obtain ⟨hxb,hyb⟩ := mem_inter.mp (ht hb)
    have xa := (mem_filter.mp hxa).2
    have ya := (mem_filter.mp hya).2
    have xb := (mem_filter.mp hxb).2
    have yb := (mem_filter.mp hyb).2
    have base : G.IsNClique 2 {a,b} := ⟨by simpa using (show a ≠ b → G.Adj a b from fun _ => e),card_pair hab⟩
    have three := base.insert (a := y) (by intro z hz; rcases (by simpa using hz : z=a ∨ z=b) with rfl|rfl <;> assumption)
    exact h4 _ (three.insert (a := x) (by
      intro z hz
      rcases (by simpa using hz : z=y ∨ z=a ∨ z=b) with rfl|rfl|rfl <;> assumption))
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image V (fun v => (N v).card) (card_pos.mp (by omega))
  let M := V \ B x
  have hMV : M ⊆ V := sdiff_subset
  have hb : B x ⊆ V := insert_subset hx (hN x)
  have hM : M.card = 40 - (N x).card := by
    rw [show M = V \ B x from rfl, card_sdiff_of_subset hb,hV,show (B x).card = (N x).card + 1 from card_insert_of_notMem (self x)]
    omega
  have left (y) (hy : y ∈ N x) : (N x).card - 6 ≤ (M ∩ N y).card := by
    have dd := dense ((mem_filter.mp hy).2)
    have min := hmin y (hN x hy)
    have sub : N y ⊆ insert x ((M ∩ N y) ∪ (N x ∩ N y)) := by
      intro z hz
      have hzV := hN y hz
      by_cases he : z = x
      · simp [he]
      by_cases hn : z ∈ N x
      · simp [hz,hn]
      · simp [M,B,hz,hzV,he,hn]
    have h := card_le_card sub
    have h1 := card_insert_le x ((M ∩ N y) ∪ (N x ∩ N y))
    have h2 := card_union_le (M ∩ N y) (N x ∩ N y)
    omega
  have right (y) (hy : y ∈ M) : 22 + (N x ∩ N y).card ≤ (N x).card + 12 := by
    have hy' := mem_sdiff.mp hy
    have hne : x ≠ y := fun eq => hy'.2 (eq ▸ mem_insert_self _ _)
    have na : ¬ G.Adj x y := fun e => hy'.2 (mem_insert_of_mem (mem_filter.mpr ⟨hy'.1,e⟩))
    exact (sparse hx hy'.1 hne na).trans (Nat.add_le_add_left (dc y) _)
  have hinc : ∑ y ∈ N x, (M ∩ N y).card = ∑ z ∈ M, (N x ∩ N z).card := by
    have eq (A : Finset (Fin n)) (hA : A ⊆ V) (y) :
        (A ∩ N y).card = ∑ z ∈ A, if G.Adj y z then 1 else 0 := by
      rw [← card_filter]
      congr 1
      ext z
      simp [N]
      exact fun hz _ => hA hz
    simp_rw [eq M hMV, eq (N x) (hN x)]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro y _
    rw [G.adj_comm]
  have dx := dc x
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < M.card by omega)
  have dd := right y hy
  have low := sum_le_sum (s := N x) (fun y hy => left y hy)
  have upper := sum_le_sum (s := M) (fun y hy => show (N x ∩ N y).card ≤ (N x).card-10 by have := right y hy; omega)
  rw [hinc] at low
  simp only [sum_const,smul_eq_mul,hM] at low upper
  have hl : 10 ≤ (N x).card := by omega
  have impossible := low.trans upper
  interval_cases (N x).card <;> norm_num at impossible

private theorem nine_tail (W : Finset (Fin n)) (h4 : G.CliqueFree 4) (hW : 9 ≤ W.card) :
    (fun (U : Finset (Fin n)) (q : ℕ) => ∃ T ⊆ U, T.card = q ∧ G.IsIndepSet T) W 3 := by
  classical
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 9) (s := W)
    (by simpa using hW)
  let F := G.comap e
  let emb : F ↪g G := SimpleGraph.Embedding.comap e G
  let embc : Fᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv emb
  have hf : F.CliqueFree 4 := fun Q hQ => h4 _ (map_clique emb hQ)
  have hn : ¬ Fᶜ.CliqueFree 3 := fun hc => nine_works Fᶜ ⟨hc,by simpa using hf⟩
  unfold CliqueFree at hn
  push Not at hn
  obtain ⟨T,hT⟩ := hn
  refine ⟨T.map e, ?_, (card_map _).trans hT.card_eq, ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact he ⟨i,rfl⟩
  · exact (SimpleGraph.isClique_compl G).mp (map_clique embc hT).isClique

private theorem independent_five_29 (h4 : G.CliqueFree 4) (hdeg : ∀ v, G.degree v ≤ 12)
    (W : Finset (Fin n)) (hW : 29 ≤ W.card) :
    ∃ S ⊆ W, S.card = 5 ∧ G.IsIndepSet S := by
  classical
  obtain ⟨V,hVW,hV⟩ := exists_subset_card_eq hW
  suffices (fun (U : Finset (Fin n)) (q : ℕ) => ∃ T ⊆ U, T.card = q ∧ G.IsIndepSet T) V 5 from by
    obtain ⟨S,hS,hs,hi⟩ := this
    exact ⟨S,hS.trans hVW,hs,hi⟩
  by_contra nope
  let N (v : Fin n) := V.filter (G.Adj v)
  let B (v : Fin n) := insert v (N v)
  have hN (v) : N v ⊆ V := filter_subset _ _
  have self (v) : v ∉ N v := by simp [N]
  have dc (v) : (N v).card ≤ 12 := by
    exact (card_le_card (show N v ⊆ G.neighborFinset v from
      fun _ hx => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2)).trans (hdeg v)
  have sparse {v w : Fin n} (hv : v ∈ V) (hw : w ∈ V) (hne : v ≠ w) (na : ¬ G.Adj v w) :
      19 + (N v ∩ N w).card ≤ (N v).card + (N w).card := by
    have small : (V \ (B v ∪ B w)).card < 9 := by
      by_contra! large
      obtain ⟨T,ht,htc,ind⟩ := nine_tail G _ h4 large
      let A : Finset (Fin n) := {v,w}
      have hA : G.IsIndepSet A := by
        rw [← isClique_compl, show (A : Set _) = {v,w} by simp [A], isClique_pair]
        exact fun _ => ⟨hne,na⟩
      have ab : A ⊆ B v ∪ B w := by
        intro u hu
        rcases (by simpa [A] using hu : u = v ∨ u = w) with rfl|rfl <;> simp [B]
      have dis : Disjoint A T := Finset.disjoint_left.mpr (fun _ ha hT => (mem_sdiff.mp (ht hT)).2 (ab ha))
      have cross (a) (ha : a ∈ A) (b) (hb : b ∈ T) (he : G.Adj a b) : False := by
        have h := mem_sdiff.mp (ht hb)
        have hn : b ∈ N a := mem_filter.mpr ⟨h.1,he⟩
        apply h.2
        rcases (by simpa [A] using ha : a = v ∨ a = w) with rfl|rfl <;> simp [B,hn]
      apply nope
      refine ⟨A ∪ T,union_subset (insert_subset hv (singleton_subset_iff.mpr hw)) (ht.trans sdiff_subset), ?_,indep_union G hA ind cross⟩
      rw [card_union_of_disjoint dis,htc,show A.card = 2 from card_pair hne]
    have cN := card_union_add_card_inter (N v) (N w)
    have incl : B v ∪ B w ⊆ insert v (insert w (N v ∪ N w)) := by
      intro x hx
      simp only [B,mem_union,mem_insert] at *
      tauto
    have us := card_le_card incl
    have i1 := card_insert_le v (insert w (N v ∪ N w))
    have i2 := card_insert_le w (N v ∪ N w)
    have hd := le_card_sdiff (B v ∪ B w) V
    omega
  have dense {x y : Fin n} (adj : G.Adj x y) : (N x ∩ N y).card ≤ 4 := by
    by_contra! h
    obtain ⟨T,ht,hs⟩ := exists_subset_card_eq (show 5 ≤ (N x ∩ N y).card by omega)
    apply nope
    refine ⟨T,ht.trans (inter_subset_left.trans (hN x)),hs,?_⟩
    intro a ha b hb hab e
    obtain ⟨hxa,hya⟩ := mem_inter.mp (ht ha)
    obtain ⟨hxb,hyb⟩ := mem_inter.mp (ht hb)
    have xa := (mem_filter.mp hxa).2
    have ya := (mem_filter.mp hya).2
    have xb := (mem_filter.mp hxb).2
    have yb := (mem_filter.mp hyb).2
    have base : G.IsNClique 2 {a,b} := ⟨by simpa using (show a ≠ b → G.Adj a b from fun _ => e),card_pair hab⟩
    have three := base.insert (a := y) (by intro z hz; rcases (by simpa using hz : z=a ∨ z=b) with rfl|rfl <;> assumption)
    exact h4 _ (three.insert (a := x) (by
      intro z hz
      rcases (by simpa using hz : z=y ∨ z=a ∨ z=b) with rfl|rfl|rfl <;> assumption))
  have lb (x) (hx : x ∈ V) : 11 ≤ (N x).card := by
    let M := V \ B x
    have hMV : M ⊆ V := sdiff_subset
    have hb : B x ⊆ V := insert_subset hx (hN x)
    have hM : M.card = 28 - (N x).card := by
      rw [show M = V \ B x from rfl, card_sdiff_of_subset hb,hV,show (B x).card = (N x).card + 1 from card_insert_of_notMem (self x)]
      omega
    have hMsmall : M.card < 18 := by
      by_contra! hh
      obtain ⟨T,ht,hc,hi⟩ := ramsey_tail G M h4 hh
      have hxT : x ∉ T := fun h => (mem_sdiff.mp (ht h)).2 (mem_insert_self _ _)
      apply nope
      refine ⟨insert x T, insert_subset hx (ht.trans hMV), ?_, ?_⟩
      · rw [card_insert_of_notMem hxT, hc]
      · have cross (a) (ha : a ∈ ({x} : Finset _)) (b) (hb : b ∈ T) (he : G.Adj a b) : False := by
          simp only [mem_singleton] at ha
          subst a
          exact (mem_sdiff.mp (ht hb)).2 (mem_insert_of_mem (mem_filter.mpr ⟨hMV (ht hb),he⟩))
        simpa using indep_union G (show G.IsIndepSet ({x} : Finset _) by simp) hi cross
    omega
  let L := V.filter (fun v => (N v).card = 11)
  have common (x) (hx : x ∈ V) : (L.Nonempty ∨ False) ∧
      ((N x).card = 11 → L.card + 8 ≤ 2 * (L ∩ N x).card) := by
    let M := V \ B x
    have hMV : M ⊆ V := sdiff_subset
    have hb : B x ⊆ V := insert_subset hx (hN x)
    have hM : M.card = 28 - (N x).card := by
      rw [show M = V \ B x from rfl, card_sdiff_of_subset hb,hV,show (B x).card = (N x).card + 1 from card_insert_of_notMem (self x)]
      omega
    have left (y) (hy : y ∈ N x) : (N y).card ≤ (M ∩ N y).card + 5 := by
      have dd := dense ((mem_filter.mp hy).2)
      have sub : N y ⊆ insert x ((M ∩ N y) ∪ (N x ∩ N y)) := by
        intro z hz
        have hzV := hN y hz
        by_cases he : z = x
        · simp [he]
        by_cases hn : z ∈ N x
        · simp [hz,hn]
        · simp [M,B,hz,hzV,he,hn]
      have h := card_le_card sub
      have h1 := card_insert_le x ((M ∩ N y) ∪ (N x ∩ N y))
      have h2 := card_union_le (M ∩ N y) (N x ∩ N y)
      omega
    have right (y) (hy : y ∈ M) : 19 + (N x ∩ N y).card ≤ (N x).card + (N y).card := by
      have hy' := mem_sdiff.mp hy
      have hne : x ≠ y := fun eq => hy'.2 (eq ▸ mem_insert_self _ _)
      have na : ¬ G.Adj x y := fun e => hy'.2 (mem_insert_of_mem (mem_filter.mpr ⟨hy'.1,e⟩))
      exact sparse hx hy'.1 hne na
    have hinc : ∑ y ∈ N x, (M ∩ N y).card = ∑ z ∈ M, (N x ∩ N z).card := by
      have eq (A : Finset (Fin n)) (hA : A ⊆ V) (y) :
          (A ∩ N y).card = ∑ z ∈ A, if G.Adj y z then 1 else 0 := by
        rw [← card_filter]
        congr 1
        ext z
        simp [N]
        exact fun hz _ => hA hz
      simp_rw [eq M hMV, eq (N x) (hN x)]
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro y _
      rw [G.adj_comm]

    have hxl := lb x hx
    have hxu := dc x
    by_cases allh : L.Nonempty
    · refine ⟨Or.inl allh,?_⟩
      intro d11
      let P := (N x).filter (fun y => (N y).card ≠ 11)
      let Q := M.filter (fun y => (N y).card = 11)
      have ll (y) (hy : y ∈ N x) : 6 + (if (N y).card ≠ 11 then 1 else 0) ≤ (M ∩ N y).card := by
        have := left y hy
        have := lb y (hN x hy)
        split <;> omega
      have rr (y) (hy : y ∈ M) : (N x ∩ N y).card + (if (N y).card = 11 then 1 else 0) ≤ 4 := by
        have := right y hy
        have := dc y
        split <;> omega
      have low := sum_le_sum (s := N x) ll
      have up := sum_le_sum (s := M) rr
      simp only [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at low up
      change (N x).card*6 + P.card ≤ _ at low
      change _ + Q.card ≤ M.card*4 at up
      rw [hinc] at low
      have splitN : (N x).card ≤ P.card + (L ∩ N x).card := by
        have hs : N x ⊆ P ∪ (L ∩ N x) := by
          intro z hz
          by_cases dd : (N z).card = 11 <;> simp [P,L,hz,hN x hz,dd]
        exact (card_le_card hs).trans (card_union_le _ _)
      have splitL : L.card ≤ 1 + (L ∩ N x).card + Q.card := by
        have hs : L ⊆ insert x ((L ∩ N x) ∪ Q) := by
          intro z hz
          have zV := (mem_filter.mp hz).1
          have dd := (mem_filter.mp hz).2
          by_cases he : z = x
          · simp [he]
          by_cases hn : z ∈ N x <;> simp [Q,M,B,hz,hn,zV,dd,he]
        have := card_le_card hs
        have := card_insert_le x ((L ∩ N x) ∪ Q)
        have := card_union_le (L ∩ N x) Q
        omega
      omega
    · exfalso
      have d12 (y) (hy : y ∈ V) : (N y).card = 12 := by
        have ne : (N y).card ≠ 11 := fun e => allh ⟨y,mem_filter.mpr ⟨hy,e⟩⟩
        have := lb y hy
        have := dc y
        omega
      have low := sum_le_sum (s := N x) (fun y hy =>
        show 7 ≤ (M ∩ N y).card by have := left y hy; have := d12 y (hN x hy); omega)
      have hi := sum_le_sum (s := M) (fun y hy =>
        show (N x ∩ N y).card ≤ 5 by have := right y hy; have := dc y; omega)
      rw [hinc] at low
      simp only [sum_const,smul_eq_mul,hM, d12 x hx] at low hi
      have := low.trans hi
      norm_num at this
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨x,hx⟩ := (common z hz).1.resolve_right id
  have hxl := (common x (mem_filter.mp hx).1).2 (mem_filter.mp hx).2
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (L ∩ N x).card by omega)
  have hyL := (mem_inter.mp hy).1
  have hyl := (common y (mem_filter.mp hyL).1).2 (mem_filter.mp hyL).2
  have adj := (mem_filter.mp (mem_inter.mp hy).2).2
  have hd := dense adj
  have hu : (L ∩ N x) ∪ (L ∩ N y) ⊆ L := union_subset inter_subset_left inter_subset_left
  have hc : (L ∩ N x) ∩ (L ∩ N y) ⊆ N x ∩ N y := by
    intro k hk
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hk).1).2,(mem_inter.mp (mem_inter.mp hk).2).2⟩
  have := card_le_card hu
  have := card_le_card hc
  have := card_union_add_card_inter (L ∩ N x) (L ∩ N y)
  omega

private theorem private_neighbor_bound (h4 : G.CliqueFree 4) {D : ℕ}
    (deg : ∀ v, G.degree v ≤ D) (S : Finset (Fin n)) (best : G.IsMaximumIndepSet S) :
    2*n ≤ (D+4)*S.card := by
  classical
  let A (v : Fin n) := S.filter (G.Adj v)
  let P (x : Fin n) := Sᶜ.filter (fun v => A v = {x})
  have pos (v) (hv : v ∈ Sᶜ) : 0 < (A v).card := by
    by_contra! empty
    have hvout := mem_compl.mp hv
    have new : G.IsIndepSet (insert v S : Finset _) := by
      rw [← isClique_compl,coe_insert,isClique_insert]
      refine ⟨(isClique_compl G).mpr best.isIndepSet,?_⟩
      intro z hz ne
      refine ⟨ne,fun adj => ?_⟩
      have : v ∉ S := hvout
      have zz : z ∈ A v := mem_filter.mpr ⟨hz,adj⟩
      have := card_pos.mpr ⟨z,zz⟩
      omega
    have h := best.maximum _ new
    rw [card_insert_of_notMem hvout] at h
    omega
  have pAdj {x v} (hv : v ∈ P x) : G.Adj v x := by
    have h := (mem_filter.mp hv).2
    have m : x ∈ A v := h ▸ mem_singleton_self _
    exact (mem_filter.mp m).2
  have pCl (x) (hx : x ∈ S) : G.IsClique (P x) := by
    intro a ha b hb ne
    by_contra no
    let B : Finset (Fin n) := {a,b}
    have iB : G.IsIndepSet B := by
      rw [← isClique_compl,show (B : Set _) = {a,b} by simp [B],isClique_pair]
      exact fun _ => ⟨ne,no⟩
    have freeA (v) (h : v ∈ P x) (z) (hz : z ∈ S.erase x) : ¬ G.Adj v z := by
      intro hadj
      have m : z ∈ A v := mem_filter.mpr ⟨(mem_erase.mp hz).2,hadj⟩
      rw [(mem_filter.mp h).2] at m
      exact (mem_erase.mp hz).1 (mem_singleton.mp m)
    have cross (v) (hv : v ∈ B) (z) (hz : z ∈ S.erase x) : ¬ G.Adj v z := by
      rcases (by simpa [B] using hv : v=a ∨ v=b) with rfl|rfl
      · exact freeA _ ha z hz
      · exact freeA _ hb z hz
    have hi := indep_union G iB (best.isIndepSet.mono (show (S.erase x : Finset _) ⊆ S from erase_subset _ _)) cross
    have dis : Disjoint B (S.erase x) := Finset.disjoint_left.mpr (by
      intro v hv hs
      have mm := (mem_erase.mp hs).2
      rcases (by simpa [B] using hv : v=a ∨ v=b) with rfl|rfl
      · exact (mem_compl.mp (mem_filter.mp ha).1) mm
      · exact (mem_compl.mp (mem_filter.mp hb).1) mm)
    have h := best.maximum _ hi
    rw [card_union_of_disjoint dis,show B.card = 2 from card_pair ne,card_erase_of_mem hx] at h
    have := card_pos.mpr ⟨x,hx⟩
    omega
  have pSmall (x) (hx : x ∈ S) : (P x).card ≤ 2 := by
    by_contra! no
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (show 3 ≤ (P x).card by omega)
    have cl : G.IsNClique 3 T := ⟨fun _ ha _ hb ne => pCl x hx (hT ha) (hT hb) ne,ht⟩
    exact h4 _ (cl.insert (a := x) (fun y hy => (pAdj (hT hy)).symm))
  have one (v) (hv : v ∈ Sᶜ) : 2 ≤ (A v).card + ∑ x ∈ S, if v ∈ P x then 1 else 0 := by
    have pp := pos v hv
    by_cases eq : (A v).card = 1
    · obtain ⟨x,hx⟩ := card_eq_one.mp eq
      have mm : x ∈ A v := hx ▸ mem_singleton_self _
      have p : v ∈ P x := mem_filter.mpr ⟨hv,hx⟩
      have sum := single_le_sum (s := S) (f := fun x => if v ∈ P x then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_filter.mp mm).1
      simp only [p,if_true] at sum
      omega
    · omega
  have incid : ∑ v ∈ Sᶜ, (A v).card ≤ S.card*D := by
    simp only [A,card_filter]
    rw [sum_comm]
    have bound := sum_le_sum (s := S) (fun x _ => show (∑ v ∈ Sᶜ, if G.Adj v x then 1 else 0) ≤ D by
      rw [← card_filter]
      refine (card_le_card (show Sᶜ.filter (fun v => G.Adj v x) ⊆ G.neighborFinset x from ?_)).trans (deg x)
      exact fun _ hv => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hv).2.symm)
    simpa using bound
  have singles : (∑ v ∈ Sᶜ, ∑ x ∈ S, if v ∈ P x then 1 else 0) ≤ S.card*2 := by
    rw [sum_comm]
    have bound := sum_le_sum (s := S) (fun x hx => show (∑ v ∈ Sᶜ, if v ∈ P x then 1 else 0) ≤ 2 by
      rw [← card_filter]
      exact (card_le_card (show Sᶜ.filter (· ∈ P x) ⊆ P x from fun _ hv => (mem_filter.mp hv).2)).trans (pSmall x hx))
    simpa using bound
  have h := sum_le_sum (s := Sᶜ) one
  rw [sum_add_distrib] at h
  simp only [sum_const, smul_eq_mul, card_compl, Fintype.card_fin] at h
  have hs := card_le_univ S
  simp only [Fintype.card_fin] at hs
  rw [Nat.add_mul,Nat.mul_comm D]
  omega


/- Specialization of @nathanrblum-lab's proof of the registered incidence bound
(PR 36843). Its two local predicates are written inline. -/
section LoneIncidence

variable {V : Type}

private theorem lone_symm {G : SimpleGraph V} {x y : V} (h : (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) x y) : (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) y x :=
  ⟨h.1.symm, fun ⟨z, hy, hx⟩ => h.2 ⟨z, hx, hy⟩⟩

private theorem indep_no_adj {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) {x y : V} (hx : x ∈ I) (hy : y ∈ I) : ¬ G.Adj x y :=
  fun h => hI hx hy h.ne h

private theorem free_of_indep {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) : (fun (U : Finset _) => (∀ a ∈ U, ∀ b ∈ U, ¬ (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) a b) ∧ (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))) I :=
  ⟨fun _ ha _ hb h => indep_no_adj hI ha hb h.1,
   fun _ ha _ hb _ _ h => indep_no_adj hI ha hb h.1⟩

private theorem free_subset {G : SimpleGraph V} {A B : Finset V} (h : A ⊆ B) (hf : (fun (U : Finset _) => (∀ a ∈ U, ∀ b ∈ U, ¬ (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) a b) ∧ (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))) B) :
    (fun (U : Finset _) => (∀ a ∈ U, ∀ b ∈ U, ¬ (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) a b) ∧ (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))) A :=
  ⟨fun a ha b hb => hf.1 a (h ha) b (h hb),
   fun a ha b hb c hc => hf.2 a (h ha) b (h hb) c (h hc)⟩

/-- An independent set can be added if its only old neighbours lie in the independent part
of the old set, and each such edge belongs to a triangle in the ambient graph. -/
private theorem free_extend {G : SimpleGraph V} {I J B X : Finset V}
    (hB : (fun (U : Finset _) => (∀ a ∈ U, ∀ b ∈ U, ¬ (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) a b) ∧ (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))) B) (hsub : B ⊆ I ∪ J)
    (hI : G.IsIndepSet (I : Set V)) (hX : G.IsIndepSet (X : Set V))
    (hl : ∀ x ∈ X, ∀ y ∈ B, y ∈ I → ¬ (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) x y)
    (hj : ∀ x ∈ X, ∀ y ∈ B, y ∈ J → ¬ G.Adj x y) : (fun (U : Finset _) => (∀ a ∈ U, ∀ b ∈ U, ¬ (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) a b) ∧ (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))) (B ∪ X) := by
  have cross (x) (hx : x ∈ X) (y) (hy : y ∈ B) : ¬ (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) x y := by
    rcases mem_union.mp (hsub hy) with hi | hj'
    · exact hl x hx y hy hi
    · exact fun h => hj x hx y hy hj' h.1
  have tri (x) (hx : x ∈ X) (a) (ha : a ∈ B) (b) (hb : b ∈ B)
      (hxa : G.Adj x a) (hxb : G.Adj x b) : ¬ G.Adj a b := by
    have haI := (mem_union.mp (hsub ha)).resolve_right (fun h => hj x hx a ha h hxa)
    have hbI := (mem_union.mp (hsub hb)).resolve_right (fun h => hj x hx b hb h hxb)
    exact indep_no_adj hI haI hbI
  constructor
  · intro a ha b hb h
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hB.1 a ha b hb h
    · exact cross b hb a ha (lone_symm h)
    · exact cross a ha b hb h
    · exact indep_no_adj hX ha hb h.1
  · intro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb <;>
      rcases mem_union.mp hc with hc | hc
    · exact hB.2 a ha b hb c hc ⟨hab, hac, hbc⟩
    · exact tri c hc a ha b hb hac.symm hbc.symm hab
    · exact tri b hb a ha c hc hab.symm hbc hac
    · exact indep_no_adj hX hb hc hbc
    · exact tri a ha b hb c hc hab hac hbc
    · exact indep_no_adj hX ha hc hac
    · exact indep_no_adj hX ha hb hab
    · exact indep_no_adj hX ha hb hab

private theorem clique_small {G : SimpleGraph V} (hG : G.CliqueFree 4) {A : Finset V}
    (hA : G.IsClique (A : Set V)) : A.card ≤ 3 := by
  by_contra h
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (show 4 ≤ A.card by omega)
  exact hG B (G.isNClique_iff.mpr ⟨IsClique.subset hBA hA, hB⟩)

private theorem clique_insert_of_adj [DecidableEq V] {G : SimpleGraph V} {A : Finset V} {x : V}
    (hA : G.IsClique (A : Set V)) (hx : ∀ y ∈ A, G.Adj x y) :
    G.IsClique ((insert x A : Finset V) : Set V) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe, mem_insert] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hab (ha.trans hb.symm)).elim
  · rw [ha]; exact hx b hb
  · rw [hb]; exact (hx a ha).symm
  · exact hA ha hb hab

private theorem free_neighbors [Fintype V] {G : SimpleGraph V} (hG : G.CliqueFree 4) (v : V) :
    (fun (U : Finset _) => (∀ a ∈ U, ∀ b ∈ U, ¬ (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) a b) ∧ (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))) (univ.filter (G.Adj v)) := by
  constructor
  · intro a ha b hb hab
    exact hab.2 ⟨v, (mem_filter.mp ha).2.symm, (mem_filter.mp hb).2.symm⟩
  · intro a ha b hb c hc ⟨hab, hac, hbc⟩
    have hT : G.IsClique (({a,b,c} : Finset V) : Set V) := by
      apply clique_insert_of_adj (clique_insert_of_adj (by simp) ?_) ?_
      · intro y hy
        obtain rfl := mem_singleton.mp hy
        exact hbc
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact hab
        · obtain rfl := mem_singleton.mp hy
          exact hac
    have hQ := clique_insert_of_adj hT (x := v) (by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact (mem_filter.mp ha).2
      rcases mem_insert.mp hy with rfl | hy
      · exact (mem_filter.mp hb).2
      obtain rfl := mem_singleton.mp hy
      exact (mem_filter.mp hc).2)
    have hc4 := clique_small hG hQ
    have hne₁ := (mem_filter.mp ha).2.ne
    have hne₂ := (mem_filter.mp hb).2.ne
    have hne₃ := (mem_filter.mp hc).2.ne
    simp [hne₁, hne₂, hne₃, hab.ne, hac.ne, hbc.ne] at hc4

private theorem sum_filter_counts (R : V → V → Prop)
    (hR : ∀ a b, R a b ↔ R b a) (A B : Finset V) :
    (∑ x ∈ A, (B.filter (R x)).card) = ∑ y ∈ B, (A.filter (R y)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  rw [hR x y]

private theorem sum_mem_count {A B : Finset V} (h : B ⊆ A) :
    (∑ x ∈ A, if x ∈ B then (1 : ℕ) else 0) = B.card := by
  have heq : A.filter (· ∈ B) = B := by
    ext x
    exact ⟨fun hx => (mem_filter.mp hx).2, fun hx => mem_filter.mpr ⟨h hx, hx⟩⟩
  rw [← Finset.sum_filter, heq, ← card_eq_sum_ones]

private theorem no_mem_of_card_zero {A : Finset V} (h : A.card = 0) {x : V} : x ∉ A := by
  rw [card_eq_zero.mp h]
  exact notMem_empty x

private theorem disjoint_compl_of_subset [Fintype V] {A B C : Finset V} (hA : A ⊆ C) (hB : B ⊆ Cᶜ) :
    Disjoint A B := Finset.disjoint_left.mpr fun _ hx hy => mem_compl.mp (hB hy) (hA hx)

/-- The lone-edge count follows solely from the cap on sets avoiding maximal cliques. -/
private theorem weighted_count [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 4) (D : ℕ)
    (hcap : ∀ F, (fun (U : Finset _) => (∀ a ∈ U, ∀ b ∈ U, ¬ (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) a b) ∧ (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))) F → F.card ≤ D) (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    (∑ x : V, (2 - (I.filter ((fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) x)).card)) + (D + 1) * I.card + (D - G.indepNum)
      ≤ (D + 4) * D := by
  let candidates := univ.powerset.filter (fun F => I ⊆ F ∧ (fun (U : Finset _) => (∀ a ∈ U, ∀ b ∈ U, ¬ (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) a b) ∧ (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))) F)
  have hcand : candidates.Nonempty := ⟨I, mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _), Subset.rfl, free_of_indep hI⟩⟩
  obtain ⟨F, hFm, hFmax⟩ := Finset.exists_max_image candidates Finset.card hcand
  obtain ⟨hIF, hF⟩ := (mem_filter.mp hFm).2
  have hmax (A : Finset V) (hIA : I ⊆ A) (hA : (fun (U : Finset _) => (∀ a ∈ U, ∀ b ∈ U, ¬ (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) a b) ∧ (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))) A) : A.card ≤ F.card :=
    hFmax A (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hIA, hA⟩)
  let J := F \ I
  let W := Fᶜ
  let dI (x : V) := (I.filter ((fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) x)).card
  let dJ (x : V) := (J.filter (G.Adj x)).card
  let A (j : V) := W.filter fun x => dI x = 0 ∧ J.filter (G.Adj x) = {j}
  let P (i : V) := W.filter fun x => dJ x = 0 ∧ I.filter ((fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) x) = {i}
  let Z := J.filter fun j => (F.filter (G.Adj j)).card = 0
  have hJ (x : V) (hx : x ∈ J) : x ∈ F := (mem_sdiff.mp hx).1
  have split (x : V) (hx : x ∈ F) : x ∈ I ∪ J := by
    by_cases hi : x ∈ I
    · exact mem_union_left _ hi
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, hi⟩)
  have hFcap := hcap F hF
  have dIzero (x i : V) (hx : dI x = 0) (hi : i ∈ I) : ¬ (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) x i :=
    fun h => no_mem_of_card_zero hx (mem_filter.mpr ⟨hi, h⟩)
  have dJzero (x j : V) (hx : dJ x = 0) (hj : j ∈ J) : ¬ G.Adj x j :=
    fun h => no_mem_of_card_zero hx (mem_filter.mpr ⟨hj, h⟩)
  have zerocase (x : V) (hx : x ∈ W) (hxi : dI x = 0) : dJ x ≠ 0 := by
    intro hxj
    have hX : G.IsIndepSet ((({x} : Finset V) : Set V)) := by simp
    have hU := free_extend hF split hI hX
      (by intro a ha i _ hi; rw [mem_singleton.mp ha]; exact dIzero x i hxi hi)
      (by intro a ha j _ hj; rw [mem_singleton.mp ha]; exact dJzero x j hxj hj)
    have h := hmax (F ∪ {x}) (fun a ha => mem_union_left _ (hIF ha)) hU
    simp [union_comm F, mem_compl.mp hx] at h
  have hAcard (j : V) (hj : j ∈ J) : (A j).card ≤ 2 := by
    have hadj (x : V) (hx : x ∈ A j) : G.Adj x j := by
      have heq := (mem_filter.mp hx).2.2
      exact (mem_filter.mp (show j ∈ J.filter (G.Adj x) by rw [heq]; simp)).2
    have hAcl : G.IsClique (A j : Set V) := by
      intro x hx y hy hxy
      by_contra hno
      let B := F.erase j
      let X : Finset V := {x,y}
      have hBs : B ⊆ F := erase_subset _ _
      have hXI : G.IsIndepSet (X : Set V) := by
        intro a ha b hb hab
        simp only [X, Finset.mem_coe, mem_insert, mem_singleton] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact (hab (ha.trans hb.symm)).elim
        · rw [ha, hb]; exact hno
        · rw [ha, hb]; exact fun h => hno h.symm
        · exact (hab (ha.trans hb.symm)).elim
      have hXA : X ⊆ A j := by
        intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact hx
        · obtain rfl := mem_singleton.mp ha; exact hy
      have hU := free_extend (free_subset hBs hF) (fun a ha => split _ (hBs ha)) hI hXI
        (by intro a ha i _ hi; exact dIzero a i (mem_filter.mp (hXA ha)).2.1 hi)
        (by
          intro a ha b hb hbJ hab
          have heq := (mem_filter.mp (hXA ha)).2.2
          have hbj := mem_singleton.mp (heq ▸ mem_filter.mpr ⟨hbJ, hab⟩)
          exact (mem_erase.mp hb).1 hbj)
      have hIB : I ⊆ B := fun a ha => mem_erase.mpr
        ⟨fun he => (mem_sdiff.mp hj).2 (he ▸ ha), hIF ha⟩
      have hle := hmax (B ∪ X) (fun a ha => mem_union_left _ (hIB ha)) hU
      rw [card_union_of_disjoint (disjoint_compl_of_subset hBs (fun a ha => (mem_filter.mp (hXA ha)).1)),
        show B.card = F.card - 1 from card_erase_of_mem (hJ j hj), show X.card = 2 by simp [X, hxy]] at hle
      omega
    have hcl := clique_insert_of_adj hAcl (x := j) (fun x hx => (hadj x hx).symm)
    have h := clique_small hG hcl
    have hjA : j ∉ A j := fun h => mem_compl.mp (mem_filter.mp h).1 (hJ j hj)
    rw [card_insert_of_notMem hjA] at h
    omega
  have hPcard (i : V) (hi : i ∈ I) : (P i).card ≤ D - F.card + 1 := by
    let B := F.erase i
    have hBs : B ⊆ F := erase_subset _ _
    have hPi (x : V) (hx : x ∈ P i) : (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) x i := by
      have heq := (mem_filter.mp hx).2.2
      exact (mem_filter.mp (show i ∈ I.filter ((fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) x) by rw [heq]; simp)).2
    have hpind : G.IsIndepSet (P i : Set V) := by
      intro x hx y hy _ hxy
      exact (hPi x hx).2 ⟨y, hxy, (hPi y hy).1.symm⟩
    have hU := free_extend (free_subset hBs hF) (fun a ha => split _ (hBs ha)) hI hpind
      (by
        intro a ha b hb hbI hab
        have heq := (mem_filter.mp ha).2.2
        have hbi := mem_singleton.mp (heq ▸ mem_filter.mpr ⟨hbI, hab⟩)
        exact (mem_erase.mp hb).1 hbi)
      (by intro a ha b _ hbJ; exact dJzero a b (mem_filter.mp ha).2.1 hbJ)
    have hle := hcap (B ∪ P i) hU
    rw [card_union_of_disjoint (disjoint_compl_of_subset hBs (fun a ha => (mem_filter.mp ha).1)),
      show B.card = F.card - 1 from card_erase_of_mem (hIF hi)] at hle
    change F.card - 1 + (P i).card ≤ D at hle
    omega
  have hiZ (x : V) (hx : x ∈ Z) (y : V) (hy : y ∈ F) : ¬ G.Adj x y := by
    intro h
    exact no_mem_of_card_zero (mem_filter.mp hx).2 (mem_filter.mpr ⟨hy, h⟩)
  have hIind : I.card + Z.card ≤ G.indepNum := by
    have hU : G.IsIndepSet ((I ∪ Z : Finset V) : Set V) := by
      intro x hx y hy hxy
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hI hx hy hxy
      · exact fun h => hiZ y hy x (hIF hx) h.symm
      · exact hiZ x hx y (hIF hy)
      · exact hiZ x hx y (hJ _ (mem_filter.mp hy).1)
    have hdis : Disjoint I Z := Finset.disjoint_left.mpr fun _ hi hz =>
      (mem_sdiff.mp (mem_filter.mp hz).1).2 hi
    simpa only [card_union_of_disjoint hdis] using hU.card_le_indepNum
  have hRow (j : V) (hj : j ∈ J) : (W.filter (G.Adj j)).card + (A j).card ≤
      D + 1 + (if j ∈ Z then 1 else 0) := by
    have hdeg := hcap _ (free_neighbors hG j)
    have hpart : (F.filter (G.Adj j)).card + (W.filter (G.Adj j)).card =
        (univ.filter (G.Adj j)).card := by
      rw [← card_union_of_disjoint (disjoint_compl_of_subset (filter_subset _ _) (filter_subset _ _))]
      congr 1
      ext x
      simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]
      by_cases hx : x ∈ F <;> simp [hx]
    have ha := hAcard j hj
    by_cases hz : j ∈ Z
    · simp only [if_pos hz]; omega
    · simp only [if_neg hz, add_zero];
      have hp : 0 < (F.filter (G.Adj j)).card := by
        by_contra h
        exact hz (mem_filter.mpr ⟨hj, by omega⟩)
      omega
  have hPoint (x : V) (hx : x ∈ W) : 2 - dI x ≤ dJ x +
      (∑ j ∈ J, if x ∈ A j then 1 else 0) + (∑ i ∈ I, if x ∈ P i then 1 else 0) := by
    by_cases hxi : dI x = 0
    · have hp := zerocase x hx hxi
      by_cases hxj : dJ x = 1
      · obtain ⟨j, heq⟩ := card_eq_one.mp hxj
        have hj : j ∈ J := (mem_filter.mp (show j ∈ J.filter (G.Adj x) by rw [heq]; simp)).1
        have hxa : x ∈ A j := mem_filter.mpr ⟨hx, hxi, heq⟩
        have hb : 1 ≤ ∑ j ∈ J, if x ∈ A j then 1 else 0 := by
          simpa only [if_pos hxa] using
            (Finset.single_le_sum (fun j _ => Nat.zero_le (if x ∈ A j then 1 else 0)) hj)
        omega
      · omega
    · by_cases hxi' : dI x = 1
      · by_cases hxj : dJ x = 0
        · obtain ⟨i, heq⟩ := card_eq_one.mp hxi'
          have hi : i ∈ I := (mem_filter.mp (show i ∈ I.filter ((fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) x) by rw [heq]; simp)).1
          have hxp : x ∈ P i := mem_filter.mpr ⟨hx, hxj, heq⟩
          have hb : 1 ≤ ∑ i ∈ I, if x ∈ P i then 1 else 0 := by
            simpa only [if_pos hxp] using
              (Finset.single_le_sum (fun i _ => Nat.zero_le (if x ∈ P i then 1 else 0)) hi)
          omega
        · omega
      · omega
  have hAcount (j : V) : (∑ x ∈ W, if x ∈ A j then 1 else 0) = (A j).card := by
    exact sum_mem_count (filter_subset _ _)
  have hPcount (i : V) : (∑ x ∈ W, if x ∈ P i then 1 else 0) = (P i).card := by
    exact sum_mem_count (filter_subset _ _)
  have hOutside : (∑ x ∈ W, (2 - dI x)) ≤
      J.card * (D + 1) + Z.card + I.card * (D - F.card + 1) := by
    calc
      _ ≤ ∑ x ∈ W, (dJ x + (∑ j ∈ J, if x ∈ A j then 1 else 0) +
          (∑ i ∈ I, if x ∈ P i then 1 else 0)) := Finset.sum_le_sum hPoint
      _ = (∑ j ∈ J, ((W.filter (G.Adj j)).card + (A j).card)) + ∑ i ∈ I, (P i).card := by
        simp only [Finset.sum_add_distrib]
        rw [show (∑ x ∈ W, dJ x) = ∑ j ∈ J, (W.filter (G.Adj j)).card from
          sum_filter_counts G.Adj (fun _ _ => ⟨Adj.symm, Adj.symm⟩) W J]
        rw [Finset.sum_comm (s := W) (t := J), Finset.sum_comm (s := W) (t := I)]
        simp only [hAcount, hPcount]
      _ ≤ (∑ j ∈ J, (D + 1 + (if j ∈ Z then 1 else 0))) + ∑ i ∈ I, (D - F.card + 1) :=
        Nat.add_le_add (Finset.sum_le_sum hRow) (Finset.sum_le_sum hPcard)
      _ = _ := by
        rw [Finset.sum_add_distrib, sum_mem_count (show Z ⊆ J from filter_subset _ _)]
        simp [Nat.mul_comm]
  have hInside : (∑ x ∈ F, (2 - dI x)) = 2 * F.card := by
    calc
      _ = ∑ _x ∈ F, (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hz : I.filter ((fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) x) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro y hy
          exact hF.1 x hx y (hIF (mem_filter.mp hy).1) (mem_filter.mp hy).2
        change 2 - (I.filter ((fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) x)).card = 2
        rw [hz]
        rfl
      _ = _ := by simp [Nat.mul_comm]
  have hW : (∑ x : V, (2 - dI x)) = 2 * F.card + ∑ x ∈ W, (2 - dI x) := by
    rw [← hInside]
    exact (Finset.sum_compl_add_sum F _).symm.trans (Nat.add_comm _ _)
  have hIFcard := card_le_card hIF
  let gap := D - F.card
  have hGsplit : D = I.card + J.card + gap := by
    have hj := card_sdiff_of_subset hIF
    change J.card = F.card - I.card at hj
    dsimp [gap]
    omega
  have hJsplit : F.card = I.card + J.card := by
    have hj := card_sdiff_of_subset hIF
    change J.card = F.card - I.card at hj
    omega
  have hprod : I.card * gap ≤ (D+3) * gap :=
    Nat.mul_le_mul_right _ (by omega)
  have hAlpha : G.indepNum ≤ D := by
    apply csSup_le'
    show ∀ k ∈ {k : ℕ | ∃ s, G.IsNIndepSet k s}, k ≤ D
    intro k hk
    obtain ⟨s, hs⟩ := hk
    rw [← hs.card_eq]
    exact hcap s (free_of_indep hs.isIndepSet)
  have hBudget : (D + 4) * D = (D+1) * I.card + J.card * (D+1) + (D+3) * gap +
      2 * I.card + 2 * J.card + D := by
    calc
      _ = (D+1) * (I.card + J.card + gap) + 2 * (I.card + J.card + gap) + D := by
        rw [← hGsplit]; ring
      _ = _ := by ring
  change (∑ x ∈ W, (2 - dI x)) ≤ J.card * (D + 1) + Z.card + I.card * (gap + 1) at hOutside
  rw [Nat.mul_add I.card gap 1, Nat.mul_one] at hOutside
  change (∑ x : V, (2 - dI x)) + (D + 1) * I.card + (D - G.indepNum) ≤ _
  rw [hW, hBudget, hJsplit, Nat.mul_add]
  omega



private theorem free_compl_transversal {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    (hU : (fun (U : Finset _) => (∀ a ∈ U, ∀ b ∈ U, ¬ (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) a b) ∧ (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))) U) : G.IsCliqueTransversal Uᶜ := by
  intro s hs
  by_contra hmiss
  have hsU : s ⊆ U := by
    intro x hx
    by_contra hxU
    exact hmiss ⟨x, hx, Finset.mem_compl.mpr hxU⟩
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (show 1 < s.card by
    have := hs.2
    omega)
  have hadj : G.Adj a b := hs.1.1 ha hb hab
  have heq : s = {a,b} := by
    apply Subset.antisymm
    · intro z hz
      by_contra he
      have hza : z ≠ a := fun h => he (Finset.mem_insert.mpr (Or.inl h))
      have hzb : z ≠ b := fun h => he (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
      exact hU.2 a (hsU ha) b (hsU hb) z (hsU hz)
        ⟨hadj, hs.1.1 ha hz hza.symm, hs.1.1 hb hz hzb.symm⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ha
      · obtain rfl := Finset.mem_singleton.mp hz
        exact hb
  have hl : (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) a b := by
    refine ⟨hadj, ?_⟩
    rintro ⟨z, haz, hbz⟩
    have hzi : z ∉ s := by simp [heq, haz.ne', hbz.ne']
    have hins : G.IsClique ((insert z s : Finset (Fin n)) : Set (Fin n)) :=
      clique_insert_of_adj hs.1.1 (by
        intro t ht
        rw [heq] at ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact haz.symm
        · obtain rfl := Finset.mem_singleton.mp ht
          exact hbz.symm)
    have h := hs.1.2 hins (Finset.subset_insert _ _)
    exact hzi (h (Finset.mem_insert_self _ _))
  exact hU.1 a (hsU ha) b (hsU hb) hl


private theorem incidence13 {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (bad : n-13 < G.cliqueTransversalNumber) (I : Finset (Fin n)) (hI : G.IsIndepSet I) :
    2*n + 13*I.card + (12-G.indepNum) ≤ 192 +
      ∑ x ∈ I, (univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)).card := by
  classical
  let R (x y : Fin n) := G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z
  let d (x : Fin n) := (I.filter (R x)).card
  have canon (A : Finset (Fin n)) (x : Fin n)
      (dec : DecidablePred (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) :
      @Finset.filter _ (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) dec A = A.filter (R x) := by
    ext y
    simp only [Finset.mem_filter,R]
  have cap (U : Finset (Fin n)) (hU : (fun (U : Finset _) => (∀ a ∈ U, ∀ b ∈ U, ¬ (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) a b) ∧ (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))) U) : U.card ≤ 12 := by
    have hτ : G.cliqueTransversalNumber ≤ Uᶜ.card := csInf_le' ⟨_, free_compl_transversal hU, rfl⟩
    rw [Finset.card_compl, Fintype.card_fin] at hτ
    have hu : U.card ≤ n := by simpa using (Finset.card_le_univ U)
    omega
  have hw := weighted_count G hG 12 cap I hI
  have hcol : (∑ x : Fin n, d x) = ∑ x ∈ I, (univ.filter (R x)).card :=
    by
      convert sum_filter_counts R (fun _ _ => ⟨lone_symm, lone_symm⟩) univ I using 1 <;>
        apply sum_congr rfl <;> intro k hk <;> apply congrArg Finset.card <;> ext y <;> simp only [mem_filter]
  have balance : 2 * n ≤ (∑ x : Fin n, d x) + ∑ x : Fin n, (2 - d x) := by
    rw [← sum_add_distrib]
    calc
      2*n = ∑ _x : Fin n, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun x _ => by omega)
  simp only [canon] at hw ⊢
  change (∑ x : Fin n, (2 - d x)) + 13*I.card + (12-G.indepNum) ≤ 192 at hw
  omega

private theorem incidence_spike {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (bad : n-13 < G.cliqueTransversalNumber) (I : Finset (Fin n)) (hI : G.IsIndepSet I) (v : Fin n) :
    2*n + 13*I.card + (12-G.indepNum) + ((I.filter (fun y => G.Adj v y ∧ ¬ ∃ z, G.Adj v z ∧ G.Adj y z)).card-2) ≤ 192 +
      ∑ x ∈ I, (univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)).card := by
  classical
  let R (x y : Fin n) := G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z
  let d (x : Fin n) := (I.filter (R x)).card
  have canon (A : Finset (Fin n)) (x : Fin n)
      (dec : DecidablePred (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) :
      @Finset.filter _ (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) dec A = A.filter (R x) := by
    ext y
    simp only [Finset.mem_filter,R]
  have cap (U : Finset (Fin n)) (hU : (fun (U : Finset _) => (∀ a ∈ U, ∀ b ∈ U, ¬ (fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z) a b) ∧ (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))) U) : U.card ≤ 12 := by
    have hτ : G.cliqueTransversalNumber ≤ Uᶜ.card := csInf_le' ⟨_, free_compl_transversal hU, rfl⟩
    rw [Finset.card_compl, Fintype.card_fin] at hτ
    have hu : U.card ≤ n := by simpa using (Finset.card_le_univ U)
    omega
  have hw := weighted_count G hG 12 cap I hI
  have hcol : (∑ x : Fin n, d x) = ∑ x ∈ I, (univ.filter (R x)).card :=
    by
      convert sum_filter_counts R (fun _ _ => ⟨lone_symm, lone_symm⟩) univ I using 1 <;>
        apply sum_congr rfl <;> intro k hk <;> apply congrArg Finset.card <;> ext y <;> simp only [mem_filter]
  have balance : 2*n + (d v-2) ≤ (∑ x : Fin n, d x) + ∑ x : Fin n, (2-d x) := by
    have one := single_le_sum (s := (univ : Finset (Fin n))) (f := fun y => d y-2) (fun _ _ => Nat.zero_le _) (mem_univ v)
    have eq : 2*n + (∑ x : Fin n, (d x-2)) = (∑ x : Fin n, d x) + ∑ x : Fin n, (2-d x) := by
      calc
        _ = ∑ x : Fin n, (2+(d x-2)) := by simp [sum_add_distrib,Nat.mul_comm]
        _ = ∑ x : Fin n, (d x+(2-d x)) := sum_congr rfl (fun x _ => by omega)
        _ = _ := sum_add_distrib
    omega
  simp only [canon] at hw ⊢
  change (∑ x : Fin n, (2 - d x)) + 13*I.card + (12-G.indepNum) ≤ 192 at hw
  change 2*n + 13*I.card + (12-G.indepNum) + (d v-2) ≤ 192 + ∑ x ∈ I, (univ.filter (R x)).card
  omega

end LoneIncidence

private theorem private_neighbor_weighted (h4 : G.CliqueFree 4) {D : ℕ}
    (deg : ∀ v, G.degree v ≤ D) (S : Finset (Fin n)) (best : G.IsMaximumIndepSet S)
    (W : Finset (Fin n)) (hW : W ⊆ Sᶜ)
    (heavy : ∀ v ∈ W, 3 ≤ (S.filter (G.Adj v)).card) :
    2*n + W.card + (∑ x ∈ S, (D-G.degree x)) ≤ (D+4)*S.card := by
  classical
  let A (v : Fin n) := S.filter (G.Adj v)
  let P (x : Fin n) := Sᶜ.filter (fun v => A v = {x})
  have pos (v) (hv : v ∈ Sᶜ) : 0 < (A v).card := by
    by_contra! empty
    have hvout := mem_compl.mp hv
    have new : G.IsIndepSet (insert v S : Finset _) := by
      rw [← isClique_compl,coe_insert,isClique_insert]
      refine ⟨(isClique_compl G).mpr best.isIndepSet,?_⟩
      intro z hz ne
      refine ⟨ne,fun adj => ?_⟩
      have : v ∉ S := hvout
      have zz : z ∈ A v := mem_filter.mpr ⟨hz,adj⟩
      have := card_pos.mpr ⟨z,zz⟩
      omega
    have h := best.maximum _ new
    rw [card_insert_of_notMem hvout] at h
    omega
  have pAdj {x v} (hv : v ∈ P x) : G.Adj v x := by
    have h := (mem_filter.mp hv).2
    have m : x ∈ A v := h ▸ mem_singleton_self _
    exact (mem_filter.mp m).2
  have pCl (x) (hx : x ∈ S) : G.IsClique (P x) := by
    intro a ha b hb ne
    by_contra no
    let B : Finset (Fin n) := {a,b}
    have iB : G.IsIndepSet B := by
      rw [← isClique_compl,show (B : Set _) = {a,b} by simp [B],isClique_pair]
      exact fun _ => ⟨ne,no⟩
    have freeA (v) (h : v ∈ P x) (z) (hz : z ∈ S.erase x) : ¬ G.Adj v z := by
      intro hadj
      have m : z ∈ A v := mem_filter.mpr ⟨(mem_erase.mp hz).2,hadj⟩
      rw [(mem_filter.mp h).2] at m
      exact (mem_erase.mp hz).1 (mem_singleton.mp m)
    have cross (v) (hv : v ∈ B) (z) (hz : z ∈ S.erase x) : ¬ G.Adj v z := by
      rcases (by simpa [B] using hv : v=a ∨ v=b) with rfl|rfl
      · exact freeA _ ha z hz
      · exact freeA _ hb z hz
    have hi := indep_union G iB (best.isIndepSet.mono (show (S.erase x : Finset _) ⊆ S from erase_subset _ _)) cross
    have dis : Disjoint B (S.erase x) := Finset.disjoint_left.mpr (by
      intro v hv hs
      have mm := (mem_erase.mp hs).2
      rcases (by simpa [B] using hv : v=a ∨ v=b) with rfl|rfl
      · exact (mem_compl.mp (mem_filter.mp ha).1) mm
      · exact (mem_compl.mp (mem_filter.mp hb).1) mm)
    have h := best.maximum _ hi
    rw [card_union_of_disjoint dis,show B.card = 2 from card_pair ne,card_erase_of_mem hx] at h
    have := card_pos.mpr ⟨x,hx⟩
    omega
  have pSmall (x) (hx : x ∈ S) : (P x).card ≤ 2 := by
    by_contra! no
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (show 3 ≤ (P x).card by omega)
    have cl : G.IsNClique 3 T := ⟨fun _ ha _ hb ne => pCl x hx (hT ha) (hT hb) ne,ht⟩
    exact h4 _ (cl.insert (a := x) (fun y hy => (pAdj (hT hy)).symm))
  have one (v) (hv : v ∈ Sᶜ) : 2 + (if v ∈ W then 1 else 0) ≤ (A v).card + ∑ x ∈ S, if v ∈ P x then 1 else 0 := by
    by_cases hw : v ∈ W
    · have hp : 3 ≤ (A v).card := heavy _ hw
      simp only [hw,if_true]
      omega
    simp only [hw,if_false,Nat.add_zero]
    have pp := pos v hv
    by_cases eq : (A v).card = 1
    · obtain ⟨x,hx⟩ := card_eq_one.mp eq
      have mm : x ∈ A v := hx ▸ mem_singleton_self _
      have p : v ∈ P x := mem_filter.mpr ⟨hv,hx⟩
      have sum := single_le_sum (s := S) (f := fun x => if v ∈ P x then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_filter.mp mm).1
      simp only [p,if_true] at sum
      omega
    · omega
  have incid : ∑ v ∈ Sᶜ, (A v).card ≤ ∑ x ∈ S, G.degree x := by
    simp only [A,card_filter]
    rw [sum_comm]
    have bound := sum_le_sum (s := S) (fun x _ => show (∑ v ∈ Sᶜ, if G.Adj v x then 1 else 0) ≤ G.degree x by
      rw [← card_filter]
      refine (card_le_card (show Sᶜ.filter (fun v => G.Adj v x) ⊆ G.neighborFinset x from ?_)).trans (show (G.neighborFinset x).card ≤ G.degree x from le_rfl)
      exact fun _ hv => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hv).2.symm)
    simpa using bound
  have singles : (∑ v ∈ Sᶜ, ∑ x ∈ S, if v ∈ P x then 1 else 0) ≤ S.card*2 := by
    rw [sum_comm]
    have bound := sum_le_sum (s := S) (fun x hx => show (∑ v ∈ Sᶜ, if v ∈ P x then 1 else 0) ≤ 2 by
      rw [← card_filter]
      exact (card_le_card (show Sᶜ.filter (· ∈ P x) ⊆ P x from fun _ hv => (mem_filter.mp hv).2)).trans (pSmall x hx))
    simpa using bound
  have h := sum_le_sum (s := Sᶜ) one
  simp only [sum_add_distrib] at h
  rw [← card_filter,filter_mem_eq_inter, inter_eq_right.mpr hW] at h
  simp only [sum_const, smul_eq_mul, card_compl, Fintype.card_fin] at h
  have hs := card_le_univ S
  simp only [Fintype.card_fin] at hs
  have exactly : (∑ x ∈ S, G.degree x) + (∑ x ∈ S, (D-G.degree x)) = S.card*D := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ S, D := sum_congr rfl (fun x _ => by have := deg x; omega)
      _ = _ := by simp
  rw [Nat.add_mul,Nat.mul_comm D]
  omega

private theorem link_extension_five (h4 : G.CliqueFree 4) (v : Fin n)
    (lv : ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card = 5) (dv : 11 ≤ G.degree v) :
    ∃ I : Finset (Fin n), I.card = 8 ∧ G.IsIndepSet I ∧ (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v ⊆ I := by
  classical
  let A := (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v
  let W := G.neighborFinset v \ A
  have sub : A ⊆ G.neighborFinset v := fun a ha => (G.mem_neighborFinset _ _).mpr (mem_filter.mp ha).2.1
  have room : 6 ≤ W.card := by
    rw [show W = G.neighborFinset v \ A from rfl,card_sdiff_of_subset sub,G.card_neighborFinset_eq_degree]
    change 6 ≤ G.degree v - ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card
    omega
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 6) (s := W) (by simpa using room)
  let Q := G.comap e
  let E : Q ↪g G := SimpleGraph.Embedding.comap e G
  let Ec : Qᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv E
  have allN (y) (hy : y ∈ W) : G.Adj v y := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1
  have tri : Q.CliqueFree 3 := by
    intro T hT
    apply h4 _ ((map_clique E hT).insert (a := v) ?_)
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact allN _ (he ⟨i,rfl⟩)
  have notri : ¬ Qᶜ.CliqueFree 3 := fun h => six_works Q ⟨tri,h⟩
  unfold CliqueFree at notri
  push Not at notri
  obtain ⟨B,hB⟩ := notri
  let T := B.map e
  have ts : T ⊆ W := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact he ⟨i,rfl⟩
  have tc : T.card = 3 := (card_map _).trans hB.card_eq
  have ti : G.IsIndepSet T := (G.isClique_compl).mp (map_clique Ec hB).isClique
  have ai : G.IsIndepSet A := by
    intro a ha b hb _ ab
    exact (mem_filter.mp ha).2.2 ⟨b,(mem_filter.mp hb).2.1,ab⟩
  have tii := indep_union G ai ti (by
    intro a ha b hb ab
    exact (mem_filter.mp ha).2.2 ⟨b,allN _ (ts hb),ab⟩)
  have dis : Disjoint A T := Finset.disjoint_left.mpr (fun _ ha ht => (mem_sdiff.mp (ts ht)).2 ha)
  exact ⟨A ∪ T,by rw [card_union_of_disjoint dis,tc]; change ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card+3=8; omega,tii,subset_union_left⟩

private theorem forbid_five (h4 : G.CliqueFree 4) (hn : 61 ≤ n)
    (bad : n-13 < G.cliqueTransversalNumber) (deg : ∀ v, G.degree v ≤ 12)
    (cap : ∀ v, ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card ≤ 5) :
    False := by
  let L := (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z))
  obtain ⟨S,hS⟩ := G.maximumIndepSet_exists
  have sc : S.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum S hS
  have count := incidence13 G h4 bad S hS.isIndepSet
  change 2*n + 13*S.card + (12-G.indepNum) ≤ 192 + ∑ x ∈ S, (L x).card at count
  have sum5 (I : Finset (Fin n)) : (∑ x ∈ I, (L x).card) ≤ I.card*5 := by
    have point (x) : (L x).card ≤ 5 := cap x
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := I) (fun x _ => point x)
  have s5 := sum5 S
  have allowance := private_neighbor_weighted G h4 deg S hS ∅ (empty_subset _) (by simp)
  simp only [card_empty,Nat.add_zero] at allowance
  have size : S.card = 8 := by omega
  have high : ∃ v, (L v).card = 5 ∧ 11 ≤ G.degree v := by
    by_contra! none
    have one (v) : 2*(L v).card ≤ 8 + (12-G.degree v) := by
      have hx : (L v).card ≤ 5 := cap v
      by_cases eq : (L v).card = 5
      · have := none v eq; omega
      · omega
    have h := sum_le_sum (s := S) (fun v _ => one v)
    rw [← mul_sum,sum_add_distrib] at h
    simp only [sum_const,smul_eq_mul,size] at h
    omega
  obtain ⟨v,lv,dv⟩ := high
  obtain ⟨I,ic,ii,hinc⟩ := link_extension_five G h4 v lv dv
  have eq : I.filter (fun y => G.Adj v y ∧ ¬ ∃ z, G.Adj v z ∧ G.Adj y z) = L v := by
    ext y
    simp only [mem_filter,L,mem_univ,true_and]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨hinc (mem_filter.mpr ⟨mem_univ _,h⟩),h⟩
  have spike := incidence_spike G h4 bad I ii v
  rw [eq,lv,ic] at spike
  change 2*n + 13*8 + (12-G.indepNum) + (5-2) ≤ 192 + ∑ u ∈ I, (L u).card at spike
  have := sum5 I
  omega


private theorem private_neighbor_stable (h4 : G.CliqueFree 4) {D : ℕ}
    (deg : ∀ v, G.degree v ≤ D) (S : Finset (Fin n)) (si : G.IsIndepSet S)
    (stable : ∀ T : Finset (Fin n), G.IsIndepSet T → (∃ x, S.erase x ⊆ T) → T.card ≤ S.card)
    (W : Finset (Fin n)) (hW : W ⊆ Sᶜ)
    (j : ℕ) (heavy : ∀ v ∈ W, 2+j ≤ (S.filter (G.Adj v)).card) :
    2*n + j*W.card + (∑ x ∈ S, (D-G.degree x)) ≤ (D+4)*S.card := by
  classical
  let A (v : Fin n) := S.filter (G.Adj v)
  let P (x : Fin n) := Sᶜ.filter (fun v => A v = {x})
  have pos (v) (hv : v ∈ Sᶜ) : 0 < (A v).card := by
    by_contra! empty
    have hvout := mem_compl.mp hv
    have new : G.IsIndepSet (insert v S : Finset _) := by
      rw [← isClique_compl,coe_insert,isClique_insert]
      refine ⟨(isClique_compl G).mpr si,?_⟩
      intro z hz ne
      refine ⟨ne,fun adj => ?_⟩
      have : v ∉ S := hvout
      have zz : z ∈ A v := mem_filter.mpr ⟨hz,adj⟩
      have := card_pos.mpr ⟨z,zz⟩
      omega
    have h := stable _ new ⟨v,(erase_subset _ _).trans (subset_insert _ _)⟩
    rw [card_insert_of_notMem hvout] at h
    omega
  have pAdj {x v} (hv : v ∈ P x) : G.Adj v x := by
    have h := (mem_filter.mp hv).2
    have m : x ∈ A v := h ▸ mem_singleton_self _
    exact (mem_filter.mp m).2
  have pCl (x) (hx : x ∈ S) : G.IsClique (P x) := by
    intro a ha b hb ne
    by_contra no
    let B : Finset (Fin n) := {a,b}
    have iB : G.IsIndepSet B := by
      rw [← isClique_compl,show (B : Set _) = {a,b} by simp [B],isClique_pair]
      exact fun _ => ⟨ne,no⟩
    have freeA (v) (h : v ∈ P x) (z) (hz : z ∈ S.erase x) : ¬ G.Adj v z := by
      intro hadj
      have m : z ∈ A v := mem_filter.mpr ⟨(mem_erase.mp hz).2,hadj⟩
      rw [(mem_filter.mp h).2] at m
      exact (mem_erase.mp hz).1 (mem_singleton.mp m)
    have cross (v) (hv : v ∈ B) (z) (hz : z ∈ S.erase x) : ¬ G.Adj v z := by
      rcases (by simpa [B] using hv : v=a ∨ v=b) with rfl|rfl
      · exact freeA _ ha z hz
      · exact freeA _ hb z hz
    have hi := indep_union G iB (si.mono (show (S.erase x : Finset _) ⊆ S from erase_subset _ _)) cross
    have dis : Disjoint B (S.erase x) := Finset.disjoint_left.mpr (by
      intro v hv hs
      have mm := (mem_erase.mp hs).2
      rcases (by simpa [B] using hv : v=a ∨ v=b) with rfl|rfl
      · exact (mem_compl.mp (mem_filter.mp ha).1) mm
      · exact (mem_compl.mp (mem_filter.mp hb).1) mm)
    have h := stable _ hi ⟨x,subset_union_right⟩
    rw [card_union_of_disjoint dis,show B.card = 2 from card_pair ne,card_erase_of_mem hx] at h
    have := card_pos.mpr ⟨x,hx⟩
    omega
  have pSmall (x) (hx : x ∈ S) : (P x).card ≤ 2 := by
    by_contra! no
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (show 3 ≤ (P x).card by omega)
    have cl : G.IsNClique 3 T := ⟨fun _ ha _ hb ne => pCl x hx (hT ha) (hT hb) ne,ht⟩
    exact h4 _ (cl.insert (a := x) (fun y hy => (pAdj (hT hy)).symm))
  have one (v) (hv : v ∈ Sᶜ) : 2 + (if v ∈ W then j else 0) ≤ (A v).card + ∑ x ∈ S, if v ∈ P x then 1 else 0 := by
    by_cases hw : v ∈ W
    · have hp : 2+j ≤ (A v).card := heavy _ hw
      simp only [hw,if_true]
      omega
    simp only [hw,if_false,Nat.add_zero]
    have pp := pos v hv
    by_cases eq : (A v).card = 1
    · obtain ⟨x,hx⟩ := card_eq_one.mp eq
      have mm : x ∈ A v := hx ▸ mem_singleton_self _
      have p : v ∈ P x := mem_filter.mpr ⟨hv,hx⟩
      have sum := single_le_sum (s := S) (f := fun x => if v ∈ P x then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_filter.mp mm).1
      simp only [p,if_true] at sum
      omega
    · omega
  have incid : ∑ v ∈ Sᶜ, (A v).card ≤ ∑ x ∈ S, G.degree x := by
    simp only [A,card_filter]
    rw [sum_comm]
    have bound := sum_le_sum (s := S) (fun x _ => show (∑ v ∈ Sᶜ, if G.Adj v x then 1 else 0) ≤ G.degree x by
      rw [← card_filter]
      refine (card_le_card (show Sᶜ.filter (fun v => G.Adj v x) ⊆ G.neighborFinset x from ?_)).trans (show (G.neighborFinset x).card ≤ G.degree x from le_rfl)
      exact fun _ hv => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hv).2.symm)
    simpa using bound
  have singles : (∑ v ∈ Sᶜ, ∑ x ∈ S, if v ∈ P x then 1 else 0) ≤ S.card*2 := by
    rw [sum_comm]
    have bound := sum_le_sum (s := S) (fun x hx => show (∑ v ∈ Sᶜ, if v ∈ P x then 1 else 0) ≤ 2 by
      rw [← card_filter]
      exact (card_le_card (show Sᶜ.filter (· ∈ P x) ⊆ P x from fun _ hv => (mem_filter.mp hv).2)).trans (pSmall x hx))
    simpa using bound
  have h := sum_le_sum (s := Sᶜ) one
  simp only [sum_add_distrib] at h
  have ws : (∑ v ∈ Sᶜ, if v ∈ W then j else 0) = j*W.card := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hW,sum_const,smul_eq_mul,Nat.mul_comm]
  rw [ws] at h
  simp only [sum_const, smul_eq_mul, card_compl, Fintype.card_fin] at h
  have hs := card_le_univ S
  simp only [Fintype.card_fin] at hs
  have exactly : (∑ x ∈ S, G.degree x) + (∑ x ∈ S, (D-G.degree x)) = S.card*D := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ S, D := sum_congr rfl (fun x _ => by have := deg x; omega)
      _ = _ := by simp
  rw [Nat.add_mul,Nat.mul_comm D]
  omega

private theorem link_five_three (h4 : G.CliqueFree 4) (v : Fin n)
    (lv : ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card = 5) (dv : 11 ≤ G.degree v) :
    ∃ I : Finset (Fin n), I.card = 8 ∧ G.IsIndepSet I ∧ (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v ⊆ I ∧ I ⊆ G.neighborFinset v := by
  classical
  let A := (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v
  let W := G.neighborFinset v \ A
  have sub : A ⊆ G.neighborFinset v := fun a ha => (G.mem_neighborFinset _ _).mpr (mem_filter.mp ha).2.1
  have room : 6 ≤ W.card := by
    rw [show W = G.neighborFinset v \ A from rfl,card_sdiff_of_subset sub,G.card_neighborFinset_eq_degree]
    change 6 ≤ G.degree v - ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card
    omega
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 6) (s := W) (by simpa using room)
  let Q := G.comap e
  let E : Q ↪g G := SimpleGraph.Embedding.comap e G
  let Ec : Qᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv E
  have allN (y) (hy : y ∈ W) : G.Adj v y := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1
  have tri : Q.CliqueFree 3 := by
    intro T hT
    apply h4 _ ((map_clique E hT).insert (a := v) ?_)
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact allN _ (he ⟨i,rfl⟩)
  have notri : ¬ Qᶜ.CliqueFree 3 := fun h => six_works Q ⟨tri,h⟩
  unfold CliqueFree at notri
  push Not at notri
  obtain ⟨B,hB⟩ := notri
  let T := B.map e
  have ts : T ⊆ W := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact he ⟨i,rfl⟩
  have tc : T.card = 3 := (card_map _).trans hB.card_eq
  have ti : G.IsIndepSet T := (G.isClique_compl).mp (map_clique Ec hB).isClique
  have ai : G.IsIndepSet A := by
    intro a ha b hb _ ab
    exact (mem_filter.mp ha).2.2 ⟨b,(mem_filter.mp hb).2.1,ab⟩
  have tii := indep_union G ai ti (by
    intro a ha b hb ab
    exact (mem_filter.mp ha).2.2 ⟨b,allN _ (ts hb),ab⟩)
  have dis : Disjoint A T := Finset.disjoint_left.mpr (fun _ ha ht => (mem_sdiff.mp (ts ht)).2 ha)
  exact ⟨A ∪ T,by rw [card_union_of_disjoint dis,tc]; change ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card+3=8; omega,tii,subset_union_left,union_subset sub (ts.trans sdiff_subset)⟩

private theorem link_six_two (h4 : G.CliqueFree 4) (v : Fin n)
    (lv : ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card = 6) (dv : 9 ≤ G.degree v) :
    ∃ I : Finset (Fin n), I.card = 8 ∧ G.IsIndepSet I ∧ (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v ⊆ I ∧ I ⊆ G.neighborFinset v := by
  classical
  let A := (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v
  let W := G.neighborFinset v \ A
  have sub : A ⊆ G.neighborFinset v := fun a ha => (G.mem_neighborFinset _ _).mpr (mem_filter.mp ha).2.1
  have room : 3 ≤ W.card := by
    rw [show W = G.neighborFinset v \ A from rfl,card_sdiff_of_subset sub,G.card_neighborFinset_eq_degree]
    change 3 ≤ G.degree v - ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card
    omega
  have allN (y) (hy : y ∈ W) : G.Adj v y := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1
  have notcl : ¬ G.IsClique (W : Set _) := by
    intro cl
    obtain ⟨T,ht,tc⟩ := exists_subset_card_eq room
    have tr : G.IsNClique 3 T := ⟨fun _ ha _ hb ne => cl (ht ha) (ht hb) ne,tc⟩
    exact h4 _ (tr.insert (a := v) (fun z hz => allN _ (ht hz)))
  simp only [SimpleGraph.IsClique,Set.Pairwise] at notcl
  push Not at notcl
  obtain ⟨a,ha,b,hb,ne,non⟩ := notcl
  let T : Finset (Fin n) := {a,b}
  have ts : T ⊆ W := insert_subset ha (singleton_subset_iff.mpr hb)
  have tc : T.card = 2 := card_pair ne
  have ti : G.IsIndepSet T := by
    rw [← isClique_compl,show (T : Set _) = {a,b} by simp [T],isClique_pair]
    exact fun _ => ⟨ne,non⟩
  have ai : G.IsIndepSet A := by
    intro a ha b hb _ ab
    exact (mem_filter.mp ha).2.2 ⟨b,(mem_filter.mp hb).2.1,ab⟩
  have tii := indep_union G ai ti (by
    intro a ha b hb ab
    exact (mem_filter.mp ha).2.2 ⟨b,allN _ (ts hb),ab⟩)
  have dis : Disjoint A T := Finset.disjoint_left.mpr (fun _ ha ht => (mem_sdiff.mp (ts ht)).2 ha)
  exact ⟨A ∪ T,by rw [card_union_of_disjoint dis,tc]; change ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card+2=8; omega,tii,subset_union_left,union_subset sub (ts.trans sdiff_subset)⟩

private theorem local_six_impossible (h4 : G.CliqueFree 4) (hn : 62 ≤ n)
    (bad : n-13 < G.cliqueTransversalNumber) (deg : ∀ v, G.degree v ≤ 12)
    (cap : ∀ v, ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card ≤ 6) (alpha : G.indepNum ≤ 9) :
    False := by
  let L := (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z))
  have cap' (u) : (L u).card ≤ 6 := cap u
  have sumcap (I : Finset (Fin n)) : (∑ x ∈ I, (L x).card) ≤ I.card*6 := by
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := I) (fun u _ => cap' u)
  have impossibleStar (S : Finset (Fin n)) (si : G.IsIndepSet S) (sc : S.card = 8) (v : Fin n)
      (sees : S ⊆ G.neighborFinset v)
      (stable : ∀ T : Finset (Fin n), G.IsIndepSet T → (∃ x, S.erase x ⊆ T) → T.card ≤ S.card) : False := by
    have out : v ∉ S := fun m => G.notMem_neighborFinset_self _ (sees m)
    have eq : S.filter (G.Adj v) = S := filter_eq_self.mpr (fun t ht => (G.mem_neighborFinset _ _).mp (sees ht))
    have h := private_neighbor_stable G h4 deg S si stable {v} (singleton_subset_iff.mpr (mem_compl.mpr out))
    -- The ordinary incidence count charges six units for this one outside vertex.
    have excess (u) (hu : u ∈ ({v} : Finset _)) : 2 + 6 ≤ (S.filter (G.Adj u)).card := by
      rw [mem_singleton.mp hu,eq,sc]
    have limit := h 6 excess
    simp only [sc,card_singleton,Nat.mul_one] at limit
    omega
  have low6 (v) (lv : (L v).card = 6) : G.degree v ≤ 8 := by
    by_contra! high
    obtain ⟨S,sc,si,sub,sees⟩ := link_six_two G h4 v lv high
    apply impossibleStar S si sc v sees
    intro T ti near
    by_contra! large
    obtain ⟨x,hx⟩ := near
    have tc := ti.card_le_indepNum
    have size : T.card = 9 := by omega
    have keep : (L v).erase x ⊆ T.filter (fun y => G.Adj v y ∧ ¬ ∃ z, G.Adj v z ∧ G.Adj y z) := by
      intro z hz
      have hz' := mem_erase.mp hz
      exact mem_filter.mpr ⟨hx (mem_erase.mpr ⟨hz'.1,sub hz'.2⟩),(mem_filter.mp hz'.2).2⟩
    have k1 := card_le_card keep
    have k2 := pred_card_le_card_erase (s := L v) (a := x)
    have scount := incidence_spike G h4 bad T ti v
    change 2*n+13*T.card+(12-G.indepNum)+_ ≤ 192+∑ u ∈ T, (L u).card at scount
    have ub := sumcap T
    omega
  obtain ⟨S,best⟩ := G.maximumIndepSet_exists
  have sc := G.maximumIndepSet_card_eq_indepNum S best
  have standard := private_neighbor_weighted G h4 deg S best ∅ (empty_subset _) (by simp)
  simp only [card_empty,Nat.add_zero] at standard
  have count := incidence13 G h4 bad S best.isIndepSet
  change 2*n+13*S.card+(12-G.indepNum) ≤ 192+∑ x ∈ S, (L x).card at count
  have nine_no : G.indepNum ≤ 8 := by
    by_contra! a
    have point (u) : 4*(L u).card ≤ 20 + (12-G.degree u) := by
      by_cases h : (L u).card = 6
      · have := low6 u h; omega
      · have := cap' u; omega
    have ss := sum_le_sum (s := S) (fun u _ => point u)
    rw [← mul_sum,sum_add_distrib] at ss
    simp only [sum_const,smul_eq_mul] at ss
    omega
  have low5 (v) (lv : (L v).card = 5) : G.degree v ≤ 10 := by
    by_contra! high
    obtain ⟨T,tc,ti,_,sees⟩ := link_five_three G h4 v lv high
    exact impossibleStar T ti tc v sees (fun U ui _ => by have := ui.card_le_indepNum; omega)
  have point (u) : 2*(L u).card ≤ 8 + (12-G.degree u) := by
    by_cases a : (L u).card = 6
    · have := low6 u a; omega
    by_cases b : (L u).card = 5
    · have := low5 u b; omega
    · have := cap' u; omega
  have ss := sum_le_sum (s := S) (fun u _ => point u)
  rw [← mul_sum,sum_add_distrib] at ss
  simp only [sum_const,smul_eq_mul] at ss
  omega

private theorem link_extension_six (h4 : G.CliqueFree 4) (v : Fin n)
    (lv : ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card = 6) (dv : 12 ≤ G.degree v) :
    ∃ I : Finset (Fin n), I.card = 9 ∧ G.IsIndepSet I ∧ (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v ⊆ I := by
  classical
  let A := (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v
  let W := G.neighborFinset v \ A
  have sub : A ⊆ G.neighborFinset v := fun a ha => (G.mem_neighborFinset _ _).mpr (mem_filter.mp ha).2.1
  have room : 6 ≤ W.card := by
    rw [show W = G.neighborFinset v \ A from rfl,card_sdiff_of_subset sub,G.card_neighborFinset_eq_degree]
    change 6 ≤ G.degree v - ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card
    omega
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 6) (s := W) (by simpa using room)
  let Q := G.comap e
  let E : Q ↪g G := SimpleGraph.Embedding.comap e G
  let Ec : Qᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv E
  have allN (y) (hy : y ∈ W) : G.Adj v y := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1
  have tri : Q.CliqueFree 3 := by
    intro T hT
    apply h4 _ ((map_clique E hT).insert (a := v) ?_)
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact allN _ (he ⟨i,rfl⟩)
  have notri : ¬ Qᶜ.CliqueFree 3 := fun h => six_works Q ⟨tri,h⟩
  unfold CliqueFree at notri
  push Not at notri
  obtain ⟨B,hB⟩ := notri
  let T := B.map e
  have ts : T ⊆ W := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact he ⟨i,rfl⟩
  have tc : T.card = 3 := (card_map _).trans hB.card_eq
  have ti : G.IsIndepSet T := (G.isClique_compl).mp (map_clique Ec hB).isClique
  have ai : G.IsIndepSet A := by
    intro a ha b hb _ ab
    exact (mem_filter.mp ha).2.2 ⟨b,(mem_filter.mp hb).2.1,ab⟩
  have tii := indep_union G ai ti (by
    intro a ha b hb ab
    exact (mem_filter.mp ha).2.2 ⟨b,allN _ (ts hb),ab⟩)
  have dis : Disjoint A T := Finset.disjoint_left.mpr (fun _ ha ht => (mem_sdiff.mp (ts ht)).2 ha)
  exact ⟨A ∪ T,by rw [card_union_of_disjoint dis,tc]; change ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card+3=9; omega,tii,subset_union_left⟩
private theorem six_needs_nine (h4 : G.CliqueFree 4) (hn : 61 ≤ n)
    (bad : n-13 < G.cliqueTransversalNumber) (deg : ∀ v, G.degree v ≤ 12)
    (cap : ∀ v, ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card ≤ 6) (alpha : G.indepNum ≤ 8) : False := by
  let L := (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z))
  have cap' (u) : (L u).card ≤ 6 := cap u
  have nofull (u) (eq : (L u).card = 6) : G.degree u < 12 := by
    by_contra! high
    obtain ⟨T,tc,ti,_⟩ := link_extension_six G h4 u eq high
    have := ti.card_le_indepNum
    omega
  have impossibleStar (S : Finset (Fin n)) (si : G.IsIndepSet S) (sc : S.card = 8) (v : Fin n)
      (sees : S ⊆ G.neighborFinset v) (sub : L v ⊆ S) (lv : 5 ≤ (L v).card) : False := by
    have out : v ∉ S := fun h => G.notMem_neighborFinset_self _ (sees h)
    have eq : S.filter (G.Adj v) = S := filter_eq_self.mpr (fun t ht => (G.mem_neighborFinset _ _).mp (sees ht))
    have stable (T : Finset (Fin n)) (ti : G.IsIndepSet T) (_ : ∃ x, S.erase x ⊆ T) :
          T.card ≤ S.card := by have := ti.card_le_indepNum; omega
    have ht := private_neighbor_stable G h4 deg S si stable {v} (singleton_subset_iff.mpr (mem_compl.mpr out)) 6 (by
      intro u hu; rw [mem_singleton.mp hu,eq,sc])
    simp only [sc,card_singleton,Nat.mul_one] at ht
    have point (u) (hu : u ∈ S) : (L u).card ≤ 5 := by
      have uv := single_le_sum (s := S) (f := fun z => 12-G.degree z) (fun _ _ => Nat.zero_le _) hu
      by_contra! b
      have eq : (L u).card = 6 := by have := cap' u; omega
      have := nofull u eq
      omega
    have sum := sum_le_sum (s := S) point
    simp only [sum_const,smul_eq_mul,sc] at sum
    have exactL : S.filter (fun y => G.Adj v y ∧ ¬ ∃ z, G.Adj v z ∧ G.Adj y z) = L v := by
      ext y
      simp only [mem_filter,L,mem_univ,true_and]
      exact ⟨fun h => h.2,fun h => ⟨sub (mem_filter.mpr ⟨mem_univ _,h⟩),h⟩⟩
    have budget := incidence_spike G h4 bad S si v
    rw [exactL,sc] at budget
    change 2*n+13*8+(12-G.indepNum)+((L v).card-2) ≤ 192+∑ u ∈ S, (L u).card at budget
    omega
  have under6 (v) (lv : (L v).card = 6) : G.degree v ≤ 8 := by
    by_contra! high
    obtain ⟨T,tc,ti,sub,sees⟩ := link_six_two G h4 v lv high
    exact impossibleStar T ti tc v sees sub (by omega)
  have under5 (v) (lv : (L v).card = 5) : G.degree v ≤ 10 := by
    by_contra! high
    obtain ⟨T,tc,ti,sub,sees⟩ := link_five_three G h4 v lv high
    exact impossibleStar T ti tc v sees sub lv.ge
  have point (u) : 2*(L u).card ≤ 8 + (12-G.degree u) := by
    by_cases a : (L u).card = 6
    · have := under6 u a; omega
    by_cases b : (L u).card = 5
    · have := under5 u b; omega
    · have := cap' u; omega
  obtain ⟨S,best⟩ := G.maximumIndepSet_exists
  have sc := G.maximumIndepSet_card_eq_indepNum S best
  have standard := private_neighbor_weighted G h4 deg S best ∅ (empty_subset _) (by simp)
  simp only [card_empty,Nat.add_zero] at standard
  have count := incidence13 G h4 bad S best.isIndepSet
  change 2*n+13*S.card+(12-G.indepNum) ≤ 192+∑ x ∈ S,(L x).card at count
  have ss := sum_le_sum (s := S) (fun u _ => point u)
  rw [← mul_sum,sum_add_distrib] at ss
  simp only [sum_const,smul_eq_mul] at ss
  omega

private theorem link_six_three (h4 : G.CliqueFree 4) (v : Fin n)
    (lv : ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card = 6) (dv : 12 ≤ G.degree v) :
    ∃ I : Finset (Fin n), I.card = 9 ∧ G.IsIndepSet I ∧ (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v ⊆ I ∧ I ⊆ G.neighborFinset v := by
  classical
  let A := (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v
  let W := G.neighborFinset v \ A
  have sub : A ⊆ G.neighborFinset v := fun a ha => (G.mem_neighborFinset _ _).mpr (mem_filter.mp ha).2.1
  have room : 6 ≤ W.card := by
    rw [show W = G.neighborFinset v \ A from rfl,card_sdiff_of_subset sub,G.card_neighborFinset_eq_degree]
    change 6 ≤ G.degree v - ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card
    omega
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 6) (s := W) (by simpa using room)
  let Q := G.comap e
  let E : Q ↪g G := SimpleGraph.Embedding.comap e G
  let Ec : Qᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv E
  have allN (y) (hy : y ∈ W) : G.Adj v y := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1
  have tri : Q.CliqueFree 3 := by
    intro T hT
    apply h4 _ ((map_clique E hT).insert (a := v) ?_)
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact allN _ (he ⟨i,rfl⟩)
  have notri : ¬ Qᶜ.CliqueFree 3 := fun h => six_works Q ⟨tri,h⟩
  unfold CliqueFree at notri
  push Not at notri
  obtain ⟨B,hB⟩ := notri
  let T := B.map e
  have ts : T ⊆ W := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact he ⟨i,rfl⟩
  have tc : T.card = 3 := (card_map _).trans hB.card_eq
  have ti : G.IsIndepSet T := (G.isClique_compl).mp (map_clique Ec hB).isClique
  have ai : G.IsIndepSet A := by
    intro a ha b hb _ ab
    exact (mem_filter.mp ha).2.2 ⟨b,(mem_filter.mp hb).2.1,ab⟩
  have tii := indep_union G ai ti (by
    intro a ha b hb ab
    exact (mem_filter.mp ha).2.2 ⟨b,allN _ (ts hb),ab⟩)
  have dis : Disjoint A T := Finset.disjoint_left.mpr (fun _ ha ht => (mem_sdiff.mp (ts ht)).2 ha)
  exact ⟨A ∪ T,by rw [card_union_of_disjoint dis,tc]; change ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card+3=9; omega,tii,subset_union_left,union_subset sub (ts.trans sdiff_subset)⟩


private theorem high_fan (h4 : G.CliqueFree 4) (hn : n = 61)
    (bad : n-13 < G.cliqueTransversalNumber) (cap : ∀ v, ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card ≤ 6)
    (alpha : G.indepNum = 9) (v : Fin n) (lv : ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card = 6)
    (active : (G.degree v = 12 ∨ ∃ y, G.Adj v y ∧ 3 ≤ (G.neighborFinset v ∩ G.neighborFinset y).card)) :
    (∃ I : Finset (Fin n), I.card = 9 ∧ G.IsIndepSet I ∧ ∀ u ∈ I, ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) u).card = 6) ∧
    (∀ a, ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) a).card ≤ 5 → G.Adj v a → ∃ z, G.Adj v z ∧ G.Adj a z) ∧
    G.IsIndepSet {a | ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) a).card ≤ 5 ∧ G.Adj v a} := by
  let L := (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z))
  let P := G.neighborFinset v \ L v
  have point (u) : (L u).card ≤ 6 := cap u
  have spike (I : Finset (Fin n)) (ic : I.card = 9) (ii : G.IsIndepSet I) (sub : L v ⊆ I) :
      ∀ u ∈ I, (L u).card = 6 := by
    have eq : I.filter (fun y => G.Adj v y ∧ ¬ ∃ z, G.Adj v z ∧ G.Adj y z) = L v := by
      ext y
      simp only [mem_filter,L,mem_univ,true_and]
      exact ⟨fun h => h.2, fun h => ⟨sub (mem_filter.mpr ⟨mem_univ _,h⟩),h⟩⟩
    have budget := incidence_spike G h4 bad I ii v
    rw [eq,lv,ic] at budget
    change 2*n+13*9+(12-G.indepNum)+(6-2) ≤ 192+∑ u ∈ I, (L u).card at budget
    intro u hu
    have d := point u
    have upper := sum_le_sum (s := I.erase u) (fun t _ => point t)
    simp only [sum_const,smul_eq_mul,card_erase_of_mem hu,ic] at upper
    have eq' := sum_erase_add I (fun u => (L u).card) hu
    omega
  have block : ∃ I : Finset (Fin n), I.card = 9 ∧ G.IsIndepSet I ∧ L v ⊆ I ∧ I ⊆ G.neighborFinset v := by
    rcases active with dv|⟨y,vy,pages⟩
    · exact link_six_three G h4 v lv dv.ge
    obtain ⟨A,ha,ac⟩ := exists_subset_card_eq pages
    have av (x) (hx : x ∈ A) : G.Adj v x := (G.mem_neighborFinset _ _).mp (mem_inter.mp (ha hx)).1
    have ay (x) (hx : x ∈ A) : G.Adj y x := (G.mem_neighborFinset _ _).mp (mem_inter.mp (ha hx)).2
    have ai : G.IsIndepSet A := by
      intro x hx z hz ne ed
      have base : G.IsNClique 2 {x,z} := ⟨by simpa using (show x ≠ z → G.Adj x z from fun _ => ed),card_pair ne⟩
      have tr := base.insert (a := y) (by
        intro t ht; rcases (by simpa using ht : t=x ∨ t=z) with rfl|rfl
        · exact ay _ hx
        · exact ay _ hz)
      exact h4 _ (tr.insert (a := v) (by
        intro t ht; rcases (by simpa using ht : t=y ∨ t=x ∨ t=z) with rfl|rfl|rfl
        · exact vy
        · exact av _ hx
        · exact av _ hz))
    have li : G.IsIndepSet (L v) := by
      intro x hx z hz _ xz
      exact (mem_filter.mp hx).2.2 ⟨z,(mem_filter.mp hz).2.1,xz⟩
    have si := indep_union G li ai (by
      intro x hx z hz xz
      exact (mem_filter.mp hx).2.2 ⟨z,av _ hz,xz⟩)
    have dis : Disjoint (L v) A := Finset.disjoint_left.mpr (fun x h1 h2 =>
      (mem_filter.mp h1).2.2 ⟨y,vy,(ay x h2).symm⟩)
    refine ⟨L v ∪ A,by rw [card_union_of_disjoint dis,lv,ac],si,subset_union_left,?_⟩
    exact union_subset (fun _ hx => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2.1)
      (fun _ hx => (G.mem_neighborFinset _ _).mpr (av _ hx))
  obtain ⟨I,ic,ii,sub,sees⟩ := block
  have hI := spike I ic ii sub
  have good (U : Finset (Fin n)) (uc : U.card = 3) (ui : G.IsIndepSet U) (us : U ⊆ P) :
      ∀ u ∈ U, (L u).card = 6 := by
    have ls : G.IsIndepSet (L v) := by
      intro a ha b hb _ e
      exact (mem_filter.mp ha).2.2 ⟨b,(mem_filter.mp hb).2.1,e⟩
    have ind := indep_union G ls ui (by
      intro a ha b hb e
      exact (mem_filter.mp ha).2.2 ⟨b,(G.mem_neighborFinset _ _).mp (mem_sdiff.mp (us hb)).1,e⟩)
    have dis : Disjoint (L v) U := Finset.disjoint_left.mpr (fun _ a b => (mem_sdiff.mp (us b)).2 a)
    have card : ((L v) ∪ U).card = 9 := by rw [card_union_of_disjoint dis,lv,uc]
    exact fun u hu => spike _ card ind subset_union_left u (mem_union_right _ hu)
  have safe (a) (lo : (L a).card ≤ 5) (e : G.Adj v a) : ∃ z, G.Adj v z ∧ G.Adj a z := by
    by_contra none
    have h := hI a (sub (mem_filter.mpr ⟨mem_univ _,e,none⟩))
    omega
  refine ⟨⟨I,ic,ii,hI⟩,safe,?_⟩
  let T := I \ L v
  have tc : T.card = 3 := by rw [show T = I \ L v from rfl,card_sdiff_of_subset sub,ic,lv]
  have ts : T ⊆ P := fun z hz => mem_sdiff.mpr ⟨sees (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
  have two (a) (lo : (L a).card ≤ 5) (e : G.Adj v a) : 2 ≤ (T.filter (G.Adj a)).card := by
    by_contra! small
    let Q := T \ (T.filter (G.Adj a))
    have room : 2 ≤ Q.card := by rw [show Q = T \ _ from rfl,card_sdiff_of_subset (filter_subset _ _),tc]; omega
    obtain ⟨B,hB,bc⟩ := exists_subset_card_eq room
    have bt : B ⊆ T := hB.trans sdiff_subset
    have nin : a ∉ B := by
      intro h; have := hI a (mem_sdiff.mp (bt h)).1; omega
    have bi : G.IsIndepSet (insert a B : Finset _) := by
      rw [← isClique_compl,coe_insert,isClique_insert]
      refine ⟨(G.isClique_compl).mpr (ii.mono (bt.trans sdiff_subset)),?_⟩
      intro z hz ne
      exact ⟨ne,fun az => (mem_sdiff.mp (hB hz)).2 (mem_filter.mpr ⟨bt hz,az⟩)⟩
    have asub : a ∈ P := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr e,by
      intro h; have := hI a (sub h); omega⟩
    have sel := good (insert a B) (by rw [card_insert_of_notMem nin,bc]) bi (insert_subset asub (bt.trans ts)) a (mem_insert_self _ _)
    omega
  intro a ha b hb ne ab
  change (L a).card ≤ 5 ∧ G.Adj v a at ha
  change (L b).card ≤ 5 ∧ G.Adj v b at hb
  have tA := two a ha.1 ha.2
  have tB := two b hb.1 hb.2
  have union : T.filter (G.Adj a) ∪ T.filter (G.Adj b) ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
  have size := card_le_card union
  have both := card_union_add_card_inter (T.filter (G.Adj a)) (T.filter (G.Adj b))
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (T.filter (G.Adj a) ∩ T.filter (G.Adj b)).card by omega)
  have za := (mem_filter.mp (mem_inter.mp hz).1).2
  have zb := (mem_filter.mp (mem_inter.mp hz).2).2
  have vz := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (ts (mem_filter.mp (mem_inter.mp hz).1).1)).1
  have base : G.IsNClique 2 {a,b} := ⟨by simpa using (show a ≠ b → G.Adj a b from fun _ => ab),card_pair ne⟩
  have tr := base.insert (a := z) (by
    intro t ht; rcases (by simpa using ht : t=a ∨ t=b) with rfl|rfl
    · exact za.symm
    · exact zb.symm)
  exact h4 _ (tr.insert (a := v) (by
    intro t ht; rcases (by simpa using ht : t=z ∨ t=a ∨ t=b) with rfl|rfl|rfl
    · exact vz
    · exact ha.2
    · exact hb.2))

private theorem five_unsaturated (h4 : G.CliqueFree 4) (hn : n = 61)
    (he : Erdos151.H n = 13) (bad : n-13 < G.cliqueTransversalNumber)
    (deg : ∀ v, G.degree v ≤ 12) (cap : ∀ v, ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) v).card ≤ 6)
    (alpha : G.indepNum = 9) :
    ∃ I : Finset (Fin n), I.card = 9 ∧ G.IsIndepSet I ∧ 5 ≤ (I.filter (fun u => ((fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)) u).card = 6 ∧ G.degree u ≤ 11 ∧ ∀ y, G.Adj u y → (G.neighborFinset u ∩ G.neighborFinset y).card ≤ 2)).card := by
  let L := (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z))
  let U := univ.filter (fun u => (L u).card = 6 ∧ G.degree u ≤ 11 ∧ ∀ y, G.Adj u y → (G.neighborFinset u ∩ G.neighborFinset y).card ≤ 2)
  change ∃ I : Finset (Fin n), I.card = 9 ∧ G.IsIndepSet I ∧ 5 ≤ (I.filter _).card
  by_contra avoid
  have small (I : Finset (Fin n)) (ic : I.card = 9) (ii : G.IsIndepSet I) :
      (I ∩ U).card ≤ 4 := by
    by_contra! big
    apply avoid
    refine ⟨I,ic,ii,?_⟩
    have eq : I ∩ U = I.filter (fun u => (L u).card = 6 ∧ G.degree u ≤ 11 ∧ ∀ y, G.Adj u y → (G.neighborFinset u ∩ G.neighborFinset y).card ≤ 2) := by
      ext u
      simp [U]
    rw [eq] at big
    exact big
  have sat : ∃ a, (L a).card = 6 ∧ (G.degree a = 12 ∨ ∃ y, G.Adj a y ∧ 3 ≤ (G.neighborFinset a ∩ G.neighborFinset y).card) := by
    by_contra no
    obtain ⟨S,hs⟩ := G.maximumIndepSet_exists
    have sc := G.maximumIndepSet_card_eq_indepNum S hs
    have inc := incidence13 G h4 bad S hs.isIndepSet
    change 2*n+13*S.card+(12-G.indepNum) ≤ 192+∑ v ∈ S, (L v).card at inc
    have point (u) : (L u).card ≤ 5 + (if u ∈ U then 1 else 0) := by
      have cp : (L u).card ≤ 6 := cap u
      by_cases eq : (L u).card = 6
      · have non : ¬ (G.degree u = 12 ∨ ∃ y, G.Adj u y ∧ 3 ≤ (G.neighborFinset u ∩ G.neighborFinset y).card) :=
          fun act => no ⟨u,eq,act⟩
        have du := deg u
        have hs : u ∈ U := mem_filter.mpr ⟨mem_univ _,eq,by
          by_contra! b; exact non (Or.inl (by omega)),fun y e => by
          by_contra! b; exact non (Or.inr ⟨y,e,b⟩)⟩
        simp [hs,eq]
      · split <;> omega
    have c := sum_le_sum (s := S) (fun u _ => point u)
    rw [sum_add_distrib,← card_filter] at c
    simp only [sum_const,smul_eq_mul] at c
    have le := small S (by omega) hs.isIndepSet
    have eq : S.filter (· ∈ U) = S ∩ U := by ext; simp
    rw [eq] at c
    omega
  obtain ⟨a,la,da⟩ := sat
  obtain ⟨⟨I,ic,ii,allHi⟩,_,_⟩ := high_fan G h4 hn bad cap alpha a la da
  let T := I \ U
  have size : 5 ≤ T.card := by
    change 5 ≤ (I \ U).card
    have := card_sdiff_add_card_inter I U
    have := small I ic ii
    omega
  have ti : G.IsIndepSet T := ii.mono (show T ⊆ I from sdiff_subset)
  have high (u) (hu : u ∈ T) : (L u).card = 6 ∧ (G.degree u = 12 ∨ ∃ y, G.Adj u y ∧ 3 ≤ (G.neighborFinset u ∩ G.neighborFinset y).card) := by
    have p := mem_sdiff.mp hu
    have eq := allHi u p.1
    refine ⟨eq,?_⟩
    by_contra h
    have := deg u
    exact p.2 (mem_filter.mpr ⟨mem_univ _,eq,by
      by_contra! b; exact h (Or.inl (by omega)),fun y e => by
      by_contra! b; exact h (Or.inr ⟨y,e,b⟩)⟩)
  let Good (Q : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
    ∀ t : Finset (Fin n), Q.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)
  have uncolor : ¬ ∃ c, Good G c := by
    rintro ⟨c,hc⟩
    have h := Erdos151.Pack_FullNeighborhood_Threshold13Support_bound_of_good_coloring G c hc
    omega
  obtain ⟨C,sub,⟨v,w,edge⟩,tri,_,_,minC,_,_⟩ :=
    Erdos151.Pack_FullNeighborhood_Threshold13Support_core_with_two_triangles
      Erdos151.Pack_FullNeighborhood_Threshold13Support_certified_link7 G h4 uncolor
  let V := C.neighborFinset v
  have vsize : 8 ≤ V.card := minC v (card_pos.mpr ⟨w,(C.mem_neighborFinset _ _).mpr edge⟩)
  have low (x) (hx : x ∈ V) : (L x).card ≤ 4 := by
    have pos : 0 < C.degree x := card_pos.mpr ⟨v,(C.mem_neighborFinset _ _).mpr ((C.mem_neighborFinset _ _).mp hx).symm⟩
    have d := minC x pos
    have dis : Disjoint (C.neighborFinset x) (L x) := Finset.disjoint_left.mpr (by
      intro u hu hL
      obtain ⟨z,zx,zu⟩ := tri x u ((C.mem_neighborFinset _ _).mp hu)
      exact (mem_filter.mp hL).2.2 ⟨z,sub zx.symm,sub zu.symm⟩)
    have us : C.neighborFinset x ∪ L x ⊆ G.neighborFinset x := by
      intro u hu
      apply (G.mem_neighborFinset _ _).mpr
      exact (mem_union.mp hu).elim (fun h => sub ((C.mem_neighborFinset _ _).mp h)) (fun h => (mem_filter.mp h).2.1)
    have ca := card_le_card us
    rw [card_union_of_disjoint dis,C.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at ca
    have := deg x
    omega
  have valid := Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free G h4 v V T
    (fun x hx => sub ((C.mem_neighborFinset _ _).mp hx))
    (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_indep ti) (by
      intro y hy
      obtain ⟨yl,yd⟩ := high y hy
      obtain ⟨_,safe,ind⟩ := high_fan G h4 hn bad cap alpha y yl yd
      exact ⟨fun x hx z hz ne => ind (show (L x).card ≤ 5 ∧ G.Adj y x from ⟨by have := low x hx.1; omega,hx.2⟩)
        (show (L z).card ≤ 5 ∧ G.Adj y z from ⟨by have := low z hz.1; omega,hz.2⟩) ne,
        fun x hx e => by
          obtain ⟨k,ky,kx⟩ := safe x (by change (L x).card ≤ 5; have := low x hx; omega) e
          exact ⟨k,ky.symm,kx.symm⟩⟩)
    (fun x hx y hy e => False.elim (ti hx hy e.ne e))
  have dis : Disjoint V T := Finset.disjoint_left.mpr (fun x hx tx => by
    have lower := (high x tx).1; have upper := low x hx; omega)
  have many : 13 ≤ (V ∪ T).card := by rw [card_union_of_disjoint dis]; omega
  have finish := Erdos151.Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free G (V ∪ T) many valid
  omega

end Proof

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1.H1 := by
  intro small large n hn hn' he G h4
  let L := (fun x : Fin n => univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z))
  by_contra! bad
  have deg (v) : G.degree v ≤ 12 := by
    have h := neighborhood_bound G v
    omega
  have barrier (I : Finset (Fin n)) (hi : I.card = 7) (ind : G.IsIndepSet I) :
      n < (I ∪ I.biUnion L).card + 41 := by
    by_contra! room
    obtain ⟨B,hB,hb,bi⟩ := independent_six G h4 deg (I ∪ I.biUnion L)ᶜ (by
      rw [card_compl,Fintype.card_fin]; omega)
    have dis : Disjoint I B := Finset.disjoint_left.mpr (fun _ hx hy =>
      (mem_compl.mp (hB hy)) (mem_union_left _ hx))
    have bound := free_pair G I B ind bi (by
      intro a ha b hb hadj
      by_contra no
      exact (mem_compl.mp (hB hb)) (mem_union_right _ (mem_biUnion.mpr
        ⟨a,ha,mem_filter.mpr ⟨mem_univ _,hadj,no⟩⟩)))
    rw [card_union_of_disjoint dis,hi,hb] at bound
    omega
  have barrier8 (I : Finset (Fin n)) (hi : I.card = 8) (ind : G.IsIndepSet I) :
      n < (I ∪ I.biUnion L).card + 29 := by
    by_contra! room
    obtain ⟨B,hB,hb,bi⟩ := independent_five_29 G h4 deg (I ∪ I.biUnion L)ᶜ (by
      rw [card_compl,Fintype.card_fin]; omega)
    have dis : Disjoint I B := Finset.disjoint_left.mpr (fun _ hx hy =>
      (mem_compl.mp (hB hy)) (mem_union_left _ hx))
    have bound := free_pair G I B ind bi (by
      intro a ha b hb hadj
      by_contra no
      exact (mem_compl.mp (hB hb)) (mem_union_right _ (mem_biUnion.mpr
        ⟨a,ha,mem_filter.mpr ⟨mem_univ _,hadj,no⟩⟩)))
    rw [card_union_of_disjoint dis,hi,hb] at bound
    omega
  obtain ⟨S,hS⟩ := G.maximumIndepSet_exists
  have hlen := private_neighbor_bound G h4 deg S hS
  obtain ⟨I,hI,hi⟩ := exists_subset_card_eq (show 8 ≤ S.card by omega)
  have ind : G.IsIndepSet I := hS.isIndepSet.mono hI
  have eight : ∃ A : Finset (Fin n), A.card = 8 ∧ G.IsIndepSet A := ⟨I,hi,ind⟩
  have incidence (A : Finset (Fin n)) (hA : G.IsIndepSet A) :
      2*n + 13*A.card + (12-G.indepNum) ≤ 192 + ∑ x ∈ A, (L x).card :=
    incidence13 G h4 (by omega) A hA
  have sc : S.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum S hS
  have alpha : G.indepNum ≤ 12 := by
    have h := free_pair G S ∅ hS.isIndepSet (by simp) (by simp)
    simp only [union_empty] at h
    omega
  have few {d : ℕ} (cap : ∀ x, (L x).card ≤ d) : (∑ x ∈ S, (L x).card) ≤ S.card*d := by
    simpa using sum_le_sum (s := S) (fun x _ => cap x)
  have budget := incidence S hS.isIndepSet
  by_cases six : ∀ x, (L x).card ≤ 6
  · have count := few six
    have smallAlpha : G.indepNum ≤ 9 := by omega
    have someSix : ∃ x, (L x).card = 6 := by
      by_contra! no
      have five (v) : (L v).card ≤ 5 := by have := six v; have := no v; omega
      exact forbid_five G h4 hn (by omega) deg five
    have order : n = 61 := by
      by_contra no
      exact local_six_impossible G h4 (by omega) (by omega) deg six smallAlpha
    have exactlyNine : G.indepNum = 9 := by
      by_contra no
      exact six_needs_nine G h4 hn (by omega) deg six (by omega)
    have crowded := five_unsaturated G h4 order he (by omega) deg six exactlyNine
    exact (Nat.not_lt_of_ge (small n order he G h4 deg eight barrier8 barrier someSix six exactlyNine crowded incidence)) bad
  · obtain ⟨v,hv⟩ := Classical.not_forall.mp six
    exact (Nat.not_lt_of_ge (large n hn hn' he G h4 deg eight barrier8 barrier ⟨v,show 7 ≤ (L v).card by omega⟩ incidence)) bad

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1
