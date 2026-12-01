import FormalConjectures.ErdosProblems.«151»
import CliqueRamseyTools
import TwoTriangles

/-! Finite clique-transversal bounds using the Fajtlowicz exchange bound,
restricted Ramsey tails and book subgraphs. The two-independent-set criterion
in free_pair is adapted from retrage's upstream PR 56431. -/
namespace CliqueLoneDegree
open SimpleGraph Finset CliqueRamseyTools
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n))

noncomputable def loneN (x : Fin n) := univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)

private def witness (W : Finset (Fin n)) (a : ℕ) :=
  ∃ T ⊆ W, T.card = a ∧ G.IsIndepSet (T : Set (Fin n))

private theorem ramsey_tail (W : Finset (Fin n)) (h4 : G.CliqueFree 4) (hW : 18 ≤ W.card) :
    witness G W 4 := by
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

private theorem forbidden_bound {d : ℕ} (h : ∀ v, (loneN G v).card ≤ d)
    (A : Finset (Fin n)) : (A ∪ A.biUnion (loneN G)).card ≤ A.card * (d+1) := by
  have h1 := card_union_le A (A.biUnion (loneN G))
  have h2 := card_biUnion_le (s := A) (t := loneN G)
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

private theorem nine_tail (W : Finset (Fin n)) (h4 : G.CliqueFree 4) (hW : 9 ≤ W.card) :
    witness G W 3 := by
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

theorem independent_five_29 (h4 : G.CliqueFree 4) (hdeg : ∀ v, G.degree v ≤ 12)
    (W : Finset (Fin n)) (hW : 29 ≤ W.card) :
    ∃ S ⊆ W, S.card = 5 ∧ G.IsIndepSet S := by
  classical
  obtain ⟨V,hVW,hV⟩ := exists_subset_card_eq hW
  suffices witness G V 5 from by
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

theorem private_neighbor_weighted (h4 : G.CliqueFree 4) {D : ℕ}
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

theorem private_neighbor_bound (h4 : G.CliqueFree 4) {D : ℕ}
    (deg : ∀ v, G.degree v ≤ D) (S : Finset (Fin n)) (best : G.IsMaximumIndepSet S) :
    2*n ≤ (D+4)*S.card := by
  have h := private_neighbor_weighted G h4 deg S best ∅ (empty_subset _) (by simp)
  simp only [card_empty,Nat.add_zero] at h
  omega

theorem degree_three_from_61 (h4 : G.CliqueFree 4) (hH : Erdos151.H n ≤ 13)
    (lone : ∀ v, (loneN G v).card ≤ 3) (hn : 61 ≤ n) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_cases deg : ∀ v, G.degree v ≤ 12
  · obtain ⟨S,hs⟩ := G.maximumIndepSet_exists
    have hsize := private_neighbor_bound G h4 deg S hs
    obtain ⟨I,hI,hc⟩ := exists_subset_card_eq (show 8 ≤ S.card by omega)
    have hi : G.IsIndepSet I := hs.isIndepSet.mono hI
    have hp := forbidden_bound G lone I
    let W := (I ∪ I.biUnion (loneN G))ᶜ
    obtain ⟨T,hT,ht,ind⟩ := independent_five_29 G h4 deg W (by
      simp only [W,card_compl,Fintype.card_fin]; omega)
    have dis : Disjoint I T := Finset.disjoint_left.mpr (fun _ hx hy =>
      (mem_compl.mp (hT hy)) (mem_union_left _ hx))
    have bound := free_pair G I T hi ind (by
      intro a ha b hb hadj
      by_contra no
      exact (mem_compl.mp (hT hb)) (mem_union_right _ (mem_biUnion.mpr
        ⟨a,ha,mem_filter.mpr ⟨mem_univ _,hadj,no⟩⟩)))
    rw [card_union_of_disjoint dis,hc,ht] at bound
    omega
  · obtain ⟨x,hx⟩ := Classical.not_forall.mp deg
    have := neighborhood_bound G x
    omega

private theorem drop_pair_local (F : Fin n → Finset (Fin n)) (A Z : Finset (Fin n))
    (q : Fin n → ℕ) (hF : ∀ x ∈ A, (F x).card ≤ q x) (hZ : ∀ x ∈ A, Z ⊆ F x) :
    (A.biUnion F).card ≤ Z.card + (∑ x ∈ A, (q x-Z.card)) := by
  let U := A.biUnion (fun x => F x \ Z)
  have sub : A.biUnion F ⊆ Z ∪ U := by
    intro y hy
    by_cases hz : y ∈ Z
    · exact mem_union_left _ hz
    · obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr ⟨hy,hz⟩⟩)
  have h1 := card_le_card sub
  have h2 := card_union_le Z U
  have h3 := card_biUnion_le (s := A) (t := fun x => F x \ Z)
  change U.card ≤ _ at h3
  have h4 := sum_le_sum (s := A) (fun x hx => show (F x \ Z).card ≤ q x-Z.card by
    rw [card_sdiff_of_subset (hZ x hx)]
    exact Nat.sub_le_sub_right (hF x hx) _)
  omega

theorem book_weight_forces_nine (h4 : G.CliqueFree 4)
    (deg : ∀ v, G.degree v ≤ 12) (x y : Fin n) (adj : G.Adj x y)
    (A : Finset (Fin n)) (ha : A ⊆ G.neighborFinset x ∩ G.neighborFinset y) (ac : A.card = 3)
    (room : 64 ≤ n + ∑ a ∈ A, (12-G.degree a))
    (excess : 126 < 2*n + ∑ a ∈ A, (12-G.degree a)) :
    ∃ S : Finset (Fin n), S.card = 9 ∧ G.IsIndepSet S := by
  classical
  by_contra! no
  have cap (S : Finset (Fin n)) (hs : G.IsIndepSet S) : S.card ≤ 8 := by
    by_contra! h
    obtain ⟨T,ht,tc⟩ := exists_subset_card_eq h
    exact no T tc (hs.mono ht)
  have aa : G.IsIndepSet A := by
    intro a h1 b h2 ne e
    obtain ⟨hxa,hya⟩ := mem_inter.mp (ha h1)
    obtain ⟨hxb,hyb⟩ := mem_inter.mp (ha h2)
    have xa := (G.mem_neighborFinset _ _).mp hxa
    have ya := (G.mem_neighborFinset _ _).mp hya
    have xb := (G.mem_neighborFinset _ _).mp hxb
    have yb := (G.mem_neighborFinset _ _).mp hyb
    have base : G.IsNClique 2 {a,b} := ⟨by simpa using (show a ≠ b → G.Adj a b from fun _ => e),card_pair ne⟩
    have three := base.insert (a := y) (by intro z hz; rcases (by simpa using hz : z=a ∨ z=b) with rfl|rfl <;> assumption)
    exact h4 _ (three.insert (a := x) (by
      intro z hz
      rcases (by simpa using hz : z=y ∨ z=a ∨ z=b) with rfl|rfl|rfl <;> assumption))
  let N (v : Fin n) := insert v (G.neighborFinset v)
  let Z : Finset (Fin n) := {x,y}
  have zc : Z.card = 2 := card_pair adj.ne
  have p (a) (h : a ∈ A) : Z ⊆ N a := by
    exact insert_subset (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp (ha h)).1).symm))
      (singleton_subset_iff.mpr (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp (ha h)).2).symm)))
  have screen := drop_pair_local N A Z (fun v => G.degree v+1) (fun v _ => card_insert_le _ _) p
  rw [zc] at screen
  have sums : (∑ v ∈ A, (G.degree v+1-2)) + (∑ v ∈ A, (12-G.degree v)) = 33 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ A, 11 := sum_congr rfl (fun v hv => by
        have up := deg v
        have pos := card_le_card (p v hv)
        have bound : (N v).card ≤ G.degree v + 1 := card_insert_le _ _
        omega)
      _ = _ := by simp [ac]
  obtain ⟨B,hB,bc,bi⟩ := independent_five_29 G h4 deg (A.biUnion N)ᶜ (by
    rw [card_compl,Fintype.card_fin]; omega)
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun t tA tB =>
    (mem_compl.mp (hB tB)) (mem_biUnion.mpr ⟨t,tA,mem_insert_self _ _⟩))
  have ind := indep_union G aa bi (by
    intro a ha b hb he
    exact (mem_compl.mp (hB hb)) (mem_biUnion.mpr ⟨a,ha,mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr he)⟩))
  let S := A ∪ B
  have sc : S.card = 8 := by simp [S,card_union_of_disjoint dis,ac,bc]
  have best : G.IsMaximumIndepSet S := ⟨ind,fun T ht => sc ▸ cap T ht⟩
  have heavyPages (v) (hv : v ∈ Z) : 3 ≤ (S.filter (G.Adj v)).card := by
    rw [← ac]
    apply card_le_card
    intro a haA
    apply mem_filter.mpr
    refine ⟨mem_union_left _ haA,?_⟩
    rcases (by simpa [Z] using hv : v=x ∨ v=y) with rfl|rfl
    · exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (ha haA)).1
    · exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (ha haA)).2
  have out : Z ⊆ Sᶜ := by
    intro v hv
    apply mem_compl.mpr
    intro hS
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (S.filter (G.Adj v)).card by have := heavyPages v hv; omega)
    have adj := (mem_filter.mp hz).2
    exact ind hS (mem_filter.mp hz).1 adj.ne adj
  have bound := private_neighbor_weighted G h4 deg S best Z out heavyPages
  have sub : A ⊆ S := subset_union_left
  have partSum := sum_le_sum_of_subset_of_nonneg (f := fun v => 12-G.degree v) sub (fun _ _ _ => Nat.zero_le _)
  rw [sc,zc] at bound
  omega

theorem nine_with_four (h4 : G.CliqueFree 4) (hn : 63 ≤ n)
    (lone : ∀ v, (loneN G v).card ≤ 4)
    (I : Finset (Fin n)) (hc : I.card = 9) (hi : G.IsIndepSet I) :
    G.cliqueTransversalNumber ≤ n-13 := by
  have hp := forbidden_bound G lone I
  obtain ⟨T,hT,ht,ind⟩ := ramsey_tail G (I ∪ I.biUnion (loneN G))ᶜ h4 (by
    rw [card_compl,Fintype.card_fin]; omega)
  have dis : Disjoint I T := Finset.disjoint_left.mpr (fun _ hx hy =>
    (mem_compl.mp (hT hy)) (mem_union_left _ hx))
  have bound := free_pair G I T hi ind (by
    intro a ha b hb hadj
    by_contra no
    exact (mem_compl.mp (hT hb)) (mem_union_right _ (mem_biUnion.mpr
      ⟨a,ha,mem_filter.mpr ⟨mem_univ _,hadj,no⟩⟩)))
  simpa [card_union_of_disjoint dis,hc,ht] using bound

theorem independent_on_carrier (h4 : G.CliqueFree 4) (U : Finset (Fin n))
    (D k : ℕ) (degree : ∀ x ∈ U, G.degree x ≤ D)
    (room : (D+4)*(k-1) < 2*U.card) :
    ∃ I ⊆ U, I.card = k ∧ G.IsIndepSet I := by
  classical
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin U.card) (s := U) (by simp)
  let Q := G.comap e
  let E : Q ↪g G := SimpleGraph.Embedding.comap e G
  have hQ : Q.CliqueFree 4 := fun T hT => h4 _ (map_clique E hT)
  have dg (x) : Q.degree x ≤ D := by
    have sub : (Q.neighborFinset x).map e ⊆ G.neighborFinset (e x) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
      exact (G.mem_neighborFinset _ _).mpr ((Q.mem_neighborFinset _ _).mp hz)
    have := card_le_card sub
    rw [card_map] at this
    exact this.trans (degree (e x) (he ⟨x,rfl⟩))
  obtain ⟨S,hS⟩ := Q.maximumIndepSet_exists
  have lb := private_neighbor_bound Q hQ dg S hS
  have enough : k ≤ S.card := by
    by_contra! hh
    have := Nat.mul_le_mul_left (D+4) (show S.card ≤ k-1 by omega)
    omega
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq enough
  refine ⟨T.map e,?_,by simpa using ht,?_⟩
  · intro y hy
    obtain ⟨z,_,rfl⟩ := mem_map.mp hy
    exact he ⟨z,rfl⟩
  · intro a ha b hb ne adj
    obtain ⟨p,hp,rfl⟩ := mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hb
    exact hS.isIndepSet (hT hp) (hT hq) (fun eq => ne (congrArg e eq)) adj

theorem low_carrier (h4 : G.CliqueFree 4) (hn : 61 ≤ n)
    (deg : ∀ v, G.degree v ≤ 12) (U : Finset (Fin n)) (D : ℕ)
    (dU : ∀ x ∈ U, G.degree x ≤ D) (lU : ∀ x ∈ U, (loneN G x).card ≤ 3)
    (room : (D+4)*7 < 2*U.card) :
    G.cliqueTransversalNumber ≤ n-13 := by
  obtain ⟨I,hI,ic,ii⟩ := independent_on_carrier G h4 U D 8 dU room
  have h1 := card_union_le I (I.biUnion (loneN G))
  have h2 := card_biUnion_le (s := I) (t := loneN G)
  have h3 := sum_le_sum (s := I) (fun v hv => lU v (hI hv))
  simp only [sum_const,smul_eq_mul,ic] at h3
  obtain ⟨T,hT,ht,ind⟩ := independent_five_29 G h4 deg (I ∪ I.biUnion (loneN G))ᶜ (by
    rw [card_compl,Fintype.card_fin]; omega)
  have dis : Disjoint I T := Finset.disjoint_left.mpr (fun _ hx hy =>
    (mem_compl.mp (hT hy)) (mem_union_left _ hx))
  have bound := free_pair G I T ii ind (by
    intro a ha b hb hadj
    by_contra no
    exact (mem_compl.mp (hT hb)) (mem_union_right _ (mem_biUnion.mpr
      ⟨a,ha,mem_filter.mpr ⟨mem_univ _,hadj,no⟩⟩)))
  simpa [card_union_of_disjoint dis,ic,ht] using bound

def Split (C : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
  ∀ t : Finset (Fin n), C.IsNClique 3 t →
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

theorem core_triangle (C : SimpleGraph (Fin n))
    (bad : ¬ ∃ c, Split C c) (critical : ∀ e ∈ C.edgeSet, ∃ c, Split (C.deleteEdges {e}) c)
    {x y : Fin n} (adj : C.Adj x y) : ∃ z, C.Adj x z ∧ C.Adj y z := by
  by_contra no
  obtain ⟨c,hc⟩ := critical s(x,y) adj
  apply bad
  refine ⟨c,fun t ht => hc _ ⟨?_,ht.card_eq⟩⟩
  intro a ha b hb ne
  apply (C.deleteEdges_adj).mpr
  refine ⟨ht.isClique ha hb ne,?_⟩
  intro badEdge
  have h : s(a,b) = s(x,y) := Set.mem_singleton_iff.mp badEdge
  have both : x ∈ t ∧ y ∈ t := by
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨ha,hb⟩
    · exact ⟨hb,ha⟩
  have missing : ¬ t ⊆ {x,y} := by
    intro inc
    have := card_le_card inc
    rw [ht.card_eq,card_pair adj.ne] at this
    omega
  obtain ⟨z,hz,out⟩ := not_subset.mp missing
  have zx : z ≠ x := fun eq => out (eq ▸ mem_insert_self _ _)
  have zy : z ≠ y := fun eq => out (eq ▸ mem_insert_of_mem (mem_singleton_self _))
  exact no ⟨z,ht.isClique both.1 hz zx.symm,ht.isClique both.2 hz zy.symm⟩

theorem core_degree_lone (C : SimpleGraph (Fin n)) (sub : C ≤ G)
    (bad : ¬ ∃ c, Split C c) (critical : ∀ e ∈ C.edgeSet, ∃ c, Split (C.deleteEdges {e}) c)
    (v : Fin n) : C.degree v + (loneN G v).card ≤ G.degree v := by
  have dis : Disjoint (C.neighborFinset v) (loneN G v) := Finset.disjoint_left.mpr (by
    intro y hy lone
    obtain ⟨z,xz,yz⟩ := core_triangle C bad critical ((C.mem_neighborFinset _ _).mp hy)
    exact (mem_filter.mp lone).2.2 ⟨z,sub xz,sub yz⟩)
  have le : C.neighborFinset v ∪ loneN G v ⊆ G.neighborFinset v := by
    intro y hy
    apply (G.mem_neighborFinset _ _).mpr
    exact (mem_union.mp hy).elim (fun h => sub ((C.mem_neighborFinset _ _).mp h)) (fun h => (mem_filter.mp h).2.1)
  have := card_le_card le
  simpa [card_union_of_disjoint dis] using this

theorem small_core (C : SimpleGraph (Fin n)) (sub : C ≤ G) (h4 : G.CliqueFree 4)
    (hn : 61 ≤ n) (deg : ∀ v, G.degree v ≤ 12) (bad : n-13 < G.cliqueTransversalNumber)
    (badC : ¬ ∃ c, Split C c) (critical : ∀ e ∈ C.edgeSet, ∃ c, Split (C.deleteEdges {e}) c)
    (minC : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (small : ∀ v, 0 < C.degree v → G.degree v < 12) :
    (univ.filter (fun v => 0 < C.degree v)).card ≤ 52 := by
  by_contra! large
  let U := univ.filter (fun v => 0 < C.degree v)
  have hD (v) (hv : v ∈ U) : G.degree v ≤ 11 := by have := small v (mem_filter.mp hv).2; omega
  have hL (v) (hv : v ∈ U) : (loneN G v).card ≤ 3 := by
    have := core_degree_lone G C sub badC critical v
    have := minC v (mem_filter.mp hv).2
    have := hD v hv
    omega
  have good := low_carrier G h4 hn deg U 11 hD hL (by change 15*7 < 2*(univ.filter _).card; omega)
  omega

theorem book_forces_nine (h4 : G.CliqueFree 4) (hn : 64 ≤ n)
    (deg : ∀ v, G.degree v ≤ 12) (x y : Fin n) (adj : G.Adj x y)
    (book : 3 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card) :
    ∃ S : Finset (Fin n), S.card = 9 ∧ G.IsIndepSet S := by
  obtain ⟨A,ha,ac⟩ := exists_subset_card_eq book
  exact book_weight_forces_nine G h4 deg x y adj A ha ac (by omega) (by omega)

theorem degree_four_from_64 (h4 : G.CliqueFree 4) (hn : 64 ≤ n)
    (hH : Erdos151.H n ≤ 13) (lone : ∀ v, (loneN G v).card ≤ 4) :
    G.cliqueTransversalNumber ≤ n-Erdos151.H n := by
  by_cases deg : ∀ v, G.degree v ≤ 12
  · by_cases cover : ∀ x y, G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2
    · exact TwoTriangles.transversal_of_two_triangles G cover
    push Not at cover
    obtain ⟨x,y,adj,book⟩ := cover
    obtain ⟨I,hc,hi⟩ := book_forces_nine G h4 hn deg x y adj book
    have := nine_with_four G h4 (by omega) lone I hc hi
    omega
  · obtain ⟨x,hx⟩ := Classical.not_forall.mp deg
    have := neighborhood_bound G x
    omega

#print axioms private_neighbor_weighted
#print axioms independent_five_29
#print axioms degree_three_from_61
#print axioms book_weight_forces_nine
#print axioms degree_four_from_64
#print axioms small_core
end CliqueLoneDegree
