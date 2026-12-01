import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1
import Mathlib

/-! Reduce orders 61–63 to two lone-degree regimes subject to a forbidden-neighborhood test.
An independent seven-set whose closed lone neighborhood leaves at least 41 vertices extends
to a free thirteen-set. A low-degree graph on those 41 vertices has an independent six-set
by a two-step incidence count and R(4,4) ≤ 18. An exchange argument guarantees an
independent eight-set in the whole graph. A separate two-step count gives an independent
five-set in any 29-vertex subset. We combine the exchange
bound with the independently registered incidence inequality of @nathanrblum-lab
(PR 36843, reducing PR 20460) to exclude maximum lone degree at most four, and
degree five unless n=61, the independence number is eight, and every vertex has at
least three lone neighbors. The certified seven-link core in the exact prerequisite
guarantees a vertex with at most four lone neighbors. An equality-case sharpening
on 48 vertices extends any specified vertex to an independent eight-set.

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
    (∃ x, (L x).card = 5) → (∀ x, 3 ≤ (L x).card ∧ (L x).card ≤ 5) →
    G.indepNum = 8 →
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
    (∃ x, 6 ≤ (L x).card) →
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
private theorem drop_shared (F : Fin n → Finset (Fin n)) (B : Finset (Fin n)) (q : ℕ)
    (hn : ∀ x ∈ B, (F x).card ≤ q) (w : Fin n) (hw : ∀ x ∈ B, w ∈ F x) :
    (B.biUnion F).card ≤ 1 + B.card * (q-1) := by
  let R := B.biUnion (fun x => (F x).erase w)
  have hsub : B.biUnion F ⊆ insert w R := by
    intro x hx
    by_cases he : x = w
    · simp [he]
    · obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨b,hb,mem_erase.mpr ⟨he,hx⟩⟩)
  have h := card_le_card hsub
  have h2 := card_insert_le w R
  have hr := card_biUnion_le (s := B) (t := fun x => (F x).erase w)
  have hs := sum_le_sum (s := B) (fun b hb =>
    show ((F b).erase w).card ≤ q-1 by rw [card_erase_of_mem (hw b hb)]; exact Nat.sub_le_sub_right (hn b hb) 1)
  simp only [sum_const, smul_eq_mul] at hs
  change R.card ≤ _ at hr
  omega

private theorem private_neighbor_excess (h4 : G.CliqueFree 4) {D : ℕ}
    (deg : ∀ v, G.degree v ≤ D) (S : Finset (Fin n)) (best : G.IsMaximumIndepSet S)
    (W : Finset (Fin n)) (hW : W ⊆ Sᶜ)
    (heavy : ∀ v ∈ W, 3 ≤ (S.filter (G.Adj v)).card) :
    2*n + W.card ≤ (D+4)*S.card := by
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
  simp only [sum_add_distrib] at h
  rw [← card_filter,filter_mem_eq_inter, inter_eq_right.mpr hW] at h
  simp only [sum_const, smul_eq_mul, card_compl, Fintype.card_fin] at h
  have hs := card_le_univ S
  simp only [Fintype.card_fin] at hs
  rw [Nat.add_mul,Nat.mul_comm D]
  omega

private theorem seven_on_whole (h4 : G.CliqueFree 4) (deg : ∀ v, G.degree v ≤ 12) (hn : 48 ≤ n) :
    ∃ S : Finset (Fin n), S.card = 7 ∧ G.IsIndepSet S := by
  classical
  by_contra! avoid
  have cap (S : Finset (Fin n)) (ind : G.IsIndepSet S) : S.card ≤ 6 := by
    by_contra! h
    obtain ⟨T,ht,tc⟩ := exists_subset_card_eq h
    exact avoid T tc (ind.mono ht)
  obtain ⟨S,hS⟩ := G.maximumIndepSet_exists
  have maxS := cap S hS.isIndepSet
  have high : ∃ v, 9 ≤ G.degree v := by
    by_contra! all
    have h := private_neighbor_bound G h4 (D := 8) (fun v => by have := all v; omega) S hS
    omega
  obtain ⟨v,hv⟩ := high
  obtain ⟨A,hA,ac,ia⟩ := nine_tail G (G.neighborFinset v) h4 hv
  let F (a : Fin n) := insert a (G.neighborFinset a)
  have shared := drop_shared F A 13 (fun a _ => (card_insert_le _ _).trans (Nat.add_le_add_right (deg a) 1))
    v (fun a ha => mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (hA ha)).symm))
  rw [ac] at shared
  obtain ⟨B,hB,bc,ib⟩ := nine_tail G (A.biUnion F)ᶜ h4 (by rw [card_compl,Fintype.card_fin]; omega)
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun t tA tB =>
    (mem_compl.mp (hB tB)) (mem_biUnion.mpr ⟨t,tA,mem_insert_self _ _⟩))
  have ind := indep_union G ia ib (by
    intro a ha b hb he
    exact (mem_compl.mp (hB hb)) (mem_biUnion.mpr ⟨a,ha,mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr he)⟩))
  let T := A ∪ B
  have tc : T.card = 6 := by simp [T,card_union_of_disjoint dis,ac,bc]
  have best : G.IsMaximumIndepSet T := ⟨ind,fun U hu => tc ▸ cap U hu⟩
  have heavy : 3 ≤ (T.filter (G.Adj v)).card := by
    rw [← ac]
    exact card_le_card (fun a ha => mem_filter.mpr ⟨mem_union_left _ ha,(G.mem_neighborFinset _ _).mp (hA ha)⟩)
  have out : v ∉ T := by
    intro h
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (T.filter (G.Adj v)).card by omega)
    have := (mem_filter.mp hz).2
    exact ind h (mem_filter.mp hz).1 this.ne this
  have h := private_neighbor_excess G h4 deg T best {v} (singleton_subset_iff.mpr (mem_compl.mpr out)) (by
    intro z hz; simpa [mem_singleton.mp hz] using heavy)
  simp only [tc,card_singleton] at h
  omega

private theorem seven_from_48 (h4 : G.CliqueFree 4) (deg : ∀ v, G.degree v ≤ 12)
    (U : Finset (Fin n)) (hU : 48 ≤ U.card) :
    ∃ T ⊆ U, T.card = 7 ∧ G.IsIndepSet T := by
  classical
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 48) (s := U) (by simpa using hU)
  let Q := G.comap e
  let E : Q ↪g G := SimpleGraph.Embedding.comap e G
  have hQ : Q.CliqueFree 4 := fun T hT => h4 _ (map_clique E hT)
  have dg (x) : Q.degree x ≤ 12 := by
    have sub : (Q.neighborFinset x).map e ⊆ G.neighborFinset (e x) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
      exact (G.mem_neighborFinset _ _).mpr ((Q.mem_neighborFinset _ _).mp hz)
    have := card_le_card sub
    rw [card_map] at this
    exact this.trans (deg (e x))
  obtain ⟨T,ht,ind⟩ := seven_on_whole Q hQ dg (by decide)
  refine ⟨T.map e,?_,by simpa using ht,?_⟩
  · intro y hy
    obtain ⟨z,_,rfl⟩ := mem_map.mp hy
    exact he ⟨z,rfl⟩
  · intro a ha b hb ne adj
    obtain ⟨p,hp,rfl⟩ := mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hb
    exact ind hp hq (fun eq => ne (congrArg e eq)) adj

private theorem eight_through (h4 : G.CliqueFree 4) (deg : ∀ v, G.degree v ≤ 12)
    (hn : 61 ≤ n) (v : Fin n) :
    ∃ S : Finset (Fin n), S.card = 8 ∧ G.IsIndepSet S ∧ v ∈ S := by
  let U := (insert v (G.neighborFinset v))ᶜ
  have bounds := card_insert_le v (G.neighborFinset v)
  have dv : (G.neighborFinset v).card ≤ 12 := deg v
  obtain ⟨T,ht,tc,ind⟩ := seven_from_48 G h4 deg U (by
    rw [show U = (insert v (G.neighborFinset v))ᶜ from rfl,card_compl,Fintype.card_fin]; omega)
  have out : v ∉ T := fun h => (mem_compl.mp (ht h)) (mem_insert_self _ _)
  refine ⟨insert v T,by rw [card_insert_of_notMem out,tc],?_,mem_insert_self _ _⟩
  rw [← isClique_compl,coe_insert,isClique_insert]
  exact ⟨(isClique_compl G).mpr ind,fun z hz ne => ⟨ne,fun e =>
    (mem_compl.mp (ht hz)) (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr e))⟩⟩

private theorem some_low (h4 : G.CliqueFree 4) (deg : ∀ v, G.degree v ≤ 12)
    (bad : n-Erdos151.H n < G.cliqueTransversalNumber) :
    ∃ v, (univ.filter (fun y => G.Adj v y ∧ ¬ ∃ z, G.Adj v z ∧ G.Adj y z)).card ≤ 4 := by
  classical
  let Good (Q : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
    ∀ t : Finset (Fin n), Q.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)
  have uncolor : ¬ ∃ c, Good G c := by
    rintro ⟨c,hc⟩
    exact (Nat.not_lt_of_ge (Erdos151.Pack_FullNeighborhood_Threshold13Support_bound_of_good_coloring G c hc)) bad
  obtain ⟨C,sub,⟨v,w,edge⟩,tri,_,_,minC,_,_⟩ :=
    Erdos151.Pack_FullNeighborhood_Threshold13Support_core_with_two_triangles
      Erdos151.Pack_FullNeighborhood_Threshold13Support_certified_link7 G h4 uncolor
  let L := univ.filter (fun y => G.Adj v y ∧ ¬ ∃ z, G.Adj v z ∧ G.Adj y z)
  have dis : Disjoint (C.neighborFinset v) L := Finset.disjoint_left.mpr (by
    intro z hz hL
    obtain ⟨t,tv,tz⟩ := tri v z ((C.mem_neighborFinset _ _).mp hz)
    exact (mem_filter.mp hL).2.2 ⟨t,sub tv.symm,sub tz.symm⟩)
  have inc : C.neighborFinset v ∪ L ⊆ G.neighborFinset v := by
    intro z hz
    exact (G.mem_neighborFinset _ _).mpr ((mem_union.mp hz).elim
      (fun m => sub ((C.mem_neighborFinset _ _).mp m)) (fun m => (mem_filter.mp m).2.1))
  have bound := card_le_card inc
  rw [card_union_of_disjoint dis,C.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at bound
  have positive : 0 < C.degree v := card_pos.mpr ⟨w,(C.mem_neighborFinset _ _).mpr edge⟩
  have := minC v positive
  have := deg v
  exact ⟨v,show L.card ≤ 4 by omega⟩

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

end LoneIncidence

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
  by_cases five : ∀ x, (L x).card ≤ 5
  · have f := few five
    have smallOrder : n ≤ 62 := by omega
    have sizeEight : G.indepNum = 8 := by omega
    have someFive : ∃ x, (L x).card = 5 := by
      by_contra! no
      have four (x) : (L x).card ≤ 4 := by have := five x; have := no x; omega
      have smaller := few four
      omega
    have through (v : Fin n) : 2*n ≤ 119 + (L v).card := by
      obtain ⟨A,ac,ai,av⟩ := eight_through G h4 deg hn v
      have count := incidence A ai
      have upper := sum_le_sum (s := A.erase v) (fun x _ => five x)
      have split := sum_erase_add A (fun x => (L x).card) av
      simp only [sum_const,smul_eq_mul,card_erase_of_mem av,ac] at upper
      omega
    obtain ⟨v,lv⟩ := some_low G h4 deg bad
    change (L v).card ≤ 4 at lv
    have order : n = 61 := by have := through v; omega
    have lower (u) : 3 ≤ (L u).card := by have := through u; omega
    exact (Nat.not_lt_of_ge (small n order he G h4 deg eight barrier8 barrier someFive (fun u => ⟨lower u,five u⟩) sizeEight incidence)) bad
  · obtain ⟨v,hv⟩ := Classical.not_forall.mp five
    exact (Nat.not_lt_of_ge (large n hn hn' he G h4 deg eight barrier8 barrier ⟨v,show 6 ≤ (L v).card by omega⟩ incidence)) bad

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1
