import FormalConjectures.ErdosProblems.«151»
import CliqueRamseyTools

/-! Two independent sets separated only from crossing lone edges give a certified
free set. We combine bounded-degree greedy extension with the checked R(4,4) ≤ 18
from the registered RamseyNumbers.ramsey_number_four_five.R1 reduction. -/
namespace CliqueLoneDegree
open SimpleGraph Finset
open scoped Classical
open CliqueRamseyTools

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

private theorem greedy_ramsey (D j : ℕ) (h4 : G.CliqueFree 4) (deg : ∀ x, G.degree x ≤ D)
    (W : Finset (Fin n)) (hW : j*(D+1)+18 ≤ W.card) : witness G W (j+4) := by
  classical
  induction j generalizing W with
  | zero => exact ramsey_tail G W h4 (by simpa using hW)
  | succ j ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < W.card by omega)
    let B := insert x (G.neighborFinset x)
    have hdeg : B.card ≤ D+1 := (card_insert_le _ _).trans (Nat.add_le_add_right (deg x) 1)
    have hrem : j*(D+1)+18 ≤ (W \ B).card := by
      have h := le_card_sdiff B W
      rw [Nat.succ_mul] at hW
      omega
    obtain ⟨T,hT,ht,ind⟩ := ih _ hrem
    have hout {y} (hy : y ∈ T) : y ∉ B := (mem_sdiff.mp (hT hy)).2
    have hxin : x ∉ T := fun hxT => hout hxT (mem_insert_self _ _)
    refine ⟨insert x T,insert_subset hx (fun _ hv => (mem_sdiff.mp (hT hv)).1), ?_, ?_⟩
    · rw [card_insert_of_notMem hxin, ht]
    · rw [← SimpleGraph.isClique_compl, coe_insert, isClique_insert]
      refine ⟨(SimpleGraph.isClique_compl G).mpr ind, ?_⟩
      intro y hy hne
      exact ⟨hne,fun hadj => hout hy (mem_insert_of_mem (G.mem_neighborFinset x y |>.mpr hadj))⟩

/-- Two independent sets with no crossing lone edge yield a clique-free witness.
This local witness is the free-pair criterion of the registered Erdős 151 reduction
cliqueFree_four.R2.H2.R3.H3.R1. -/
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


/-- If a known independent set has a small closed lone neighborhood, one can
complete it to a free set by looking for an independent set in the remainder. -/
theorem independent_completion {D j : ℕ} (h4 : G.CliqueFree 4) (deg : ∀ x, G.degree x ≤ D)
    (A : Finset (Fin n)) (hi : G.IsIndepSet A)
    (room : (A ∪ A.biUnion (loneN G)).card + (j*(D+1)+18) ≤ n) :
    G.cliqueTransversalNumber ≤ n-(A.card+(j+4)) := by
  let W := (A ∪ A.biUnion (loneN G))ᶜ
  obtain ⟨B,hB,hb,hind⟩ := greedy_ramsey G D j h4 deg W (by
    simp only [W,card_compl,Fintype.card_fin]
    omega)
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun _ hx hy =>
    (mem_compl.mp (hB hy)) (mem_union_left _ hx))
  have h := free_pair G A B hi hind (by
    intro a ha b hb hadj
    by_contra hn
    exact (mem_compl.mp (hB hb)) (mem_union_right _ (mem_biUnion.mpr
      ⟨a,ha,mem_filter.mpr ⟨mem_univ _,hadj,hn⟩⟩)))
  simpa [card_union_of_disjoint dis,hb] using h

private theorem forbidden_bound {d : ℕ} (h : ∀ v, (loneN G v).card ≤ d)
    (A : Finset (Fin n)) : (A ∪ A.biUnion (loneN G)).card ≤ A.card * (d+1) := by
  have h1 := card_union_le A (A.biUnion (loneN G))
  have h2 := card_biUnion_le (s := A) (t := loneN G)
  have h3 := sum_le_sum (s := A) (fun v _ => h v)
  simp only [sum_const,smul_eq_mul] at h3
  rw [Nat.mul_add_one]
  omega

/-- A uniform maximum lone degree d allows two independent Ramsey tails with
a deterministic bound on the forbidden vertices between them. -/
theorem two_tails {D d i j : ℕ} (h4 : G.CliqueFree 4)
    (deg : ∀ v, G.degree v ≤ D) (lone : ∀ v, (loneN G v).card ≤ d)
    (roomA : i*(D+1)+18 ≤ n) (roomB : (i+4)*(d+1)+(j*(D+1)+18) ≤ n) :
    G.cliqueTransversalNumber ≤ n-((i+4)+(j+4)) := by
  obtain ⟨A,_,ha,hi⟩ := greedy_ramsey G D i h4 deg univ (by simpa using roomA)
  have b := forbidden_bound G lone A
  rw [ha] at b
  simpa [ha] using independent_completion G (j := j) h4 deg A hi (by omega)

theorem lone_degree_one (h4 : G.CliqueFree 4) (deg : ∀ v, G.degree v ≤ 12)
    (lone : ∀ v, (loneN G v).card ≤ 1) (hn : 58 ≤ n) :
    G.cliqueTransversalNumber ≤ n-13 :=
  two_tails G (i := 3) (j := 2) h4 deg lone (by omega) (by omega)


private theorem lone_symm {x y : Fin n} (xy : y ∈ loneN G x) : x ∈ loneN G y := by
  obtain ⟨_,h,hn⟩ := mem_filter.mp xy
  exact mem_filter.mpr ⟨mem_univ _,h.symm, fun ⟨z,hz,hz'⟩ => hn ⟨z,hz',hz⟩⟩

private theorem indep_union {A B : Finset (Fin n)} (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (hc : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : G.IsIndepSet (A ∪ B : Finset _) := by
  rintro x hx y hy hne hadj
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact ha hx hy hne hadj
  · exact hc x hx y hy hadj
  · exact hc y hy x hx hadj.symm
  · exact hb hx hy hne hadj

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

/-- A lone star has independent leaves. Forcing these leaves into the first
independent set saves all but one occurrence of the center in the forbidden
neighborhood; the same correction applies to the ordinary closed neighborhoods. -/
private theorem star_prefix {D d i : ℕ} (h4 : G.CliqueFree 4)
    (deg : ∀ v, G.degree v ≤ D) (lone : ∀ v, (loneN G v).card ≤ d)
    (w : Fin n) (A : Finset (Fin n)) (star : A ⊆ loneN G w)
    (roomA : 1 + A.card*D + (i*(D+1)+18) ≤ n)
    : ∃ I : Finset (Fin n), G.IsIndepSet I ∧ I.card = A.card+(i+4) ∧
      (I ∪ I.biUnion (loneN G)).card ≤ A.card+(i+4)+(1+A.card*(d-1))+(i+4)*d := by
  classical
  let closed (v : Fin n) := insert v (G.neighborFinset v)
  have hc (v) : (closed v).card ≤ D+1 := (card_insert_le _ _).trans (Nat.add_le_add_right (deg v) 1)
  have wmem (v) (hv : v ∈ A) : w ∈ closed v :=
    mem_insert_of_mem (G.mem_neighborFinset _ _ |>.mpr (mem_filter.mp (star hv)).2.1.symm)
  have hclosed := drop_shared closed A (D+1) (fun v _ => hc v) w wmem
  have hA : G.IsIndepSet A := by
    intro a ha b hb _ he
    exact (mem_filter.mp (star ha)).2.2 ⟨b,(mem_filter.mp (star hb)).2.1,he⟩
  obtain ⟨B,hB,hb,ind⟩ := greedy_ramsey G D i h4 deg (A.biUnion closed)ᶜ (by
    rw [card_compl,Fintype.card_fin]
    simp at hclosed
    omega)
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun v hv hv' =>
    (mem_compl.mp (hB hv')) (mem_biUnion.mpr ⟨v,hv,mem_insert_self _ _⟩))
  have hI := indep_union G hA ind (by
    intro a ha b hb he
    exact (mem_compl.mp (hB hb)) (mem_biUnion.mpr
      ⟨a,ha,mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr he)⟩))
  have hlo := drop_shared (loneN G) A d (fun v _ => lone v) w
    (fun _ hv => lone_symm G (star hv))
  have hBl := card_biUnion_le (s := B) (t := loneN G)
  have hs := sum_le_sum (s := B) (fun v _ => lone v)
  simp only [sum_const,smul_eq_mul,hb] at hs
  have hAB : (A ∪ B).card = A.card+(i+4) := by rw [card_union_of_disjoint dis,hb]
  refine ⟨A ∪ B,hI,hAB,?_⟩
  have h1 := card_union_le (A ∪ B) ((A ∪ B).biUnion (loneN G))
  have h2 := card_union_le (A.biUnion (loneN G)) (B.biUnion (loneN G))
  rw [union_biUnion] at h1 ⊢
  omega

theorem lone_star_completion {D d i j : ℕ} (h4 : G.CliqueFree 4)
    (deg : ∀ v, G.degree v ≤ D) (lone : ∀ v, (loneN G v).card ≤ d)
    (w : Fin n) (A : Finset (Fin n)) (star : A ⊆ loneN G w)
    (roomA : 1 + A.card*D + (i*(D+1)+18) ≤ n)
    (roomB : A.card + (i+4) + (1 + A.card*(d-1)) + (i+4)*d + (j*(D+1)+18) ≤ n) :
    G.cliqueTransversalNumber ≤ n-(A.card+(i+4)+(j+4)) := by
  obtain ⟨I,hi,hc,hp⟩ := star_prefix G h4 deg lone w A star roomA
  simpa [hc] using independent_completion G (j := j) h4 deg I hi (by omega)

theorem lone_degree_two (h4 : G.CliqueFree 4) (deg : ∀ v, G.degree v ≤ 12)
    (lone : ∀ v, (loneN G v).card ≤ 2) (hn : 64 ≤ n) :
    G.cliqueTransversalNumber ≤ n-13 := by
  by_cases h : ∀ v, (loneN G v).card ≤ 1
  · exact lone_degree_one G h4 deg h (by omega)
  push Not at h
  obtain ⟨w,hw⟩ := h
  have eq : (loneN G w).card = 2 := by have := lone w; omega
  simpa [eq] using lone_star_completion G (i := 1) (j := 2)
    h4 deg lone w (loneN G w) (Subset.rfl) (by rw [eq]; omega) (by rw [eq]; omega)

#print axioms lone_degree_two


theorem lone_degree_four (h4 : G.CliqueFree 4) (deg : ∀ v, G.degree v ≤ 12)
    (lone : ∀ v, (loneN G v).card ≤ 4) (hn : 68 ≤ n) :
    G.cliqueTransversalNumber ≤ n-13 := by
  by_cases h3 : ∀ v, (loneN G v).card ≤ 3
  · by_cases h2 : ∀ v, (loneN G v).card ≤ 2
    · exact lone_degree_two G h4 deg h2 (by omega)
    · push Not at h2
      obtain ⟨w,hw⟩ := h2
      have eq : (loneN G w).card = 3 := by have := h3 w; omega
      simpa [eq] using lone_star_completion G (i := 1) (j := 1)
        h4 deg h3 w (loneN G w) Subset.rfl (by rw [eq]; omega) (by rw [eq]; omega)
  · push Not at h3
    obtain ⟨w,hw⟩ := h3
    have eq : (loneN G w).card = 4 := by have := lone w; omega
    simpa [eq] using lone_star_completion G (i := 0) (j := 1)
      h4 deg lone w (loneN G w) Subset.rfl (by rw [eq]; omega) (by rw [eq]; omega)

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

/-- Finite exact subclasses of Erdős 151. A high ambient degree directly
provides a sufficiently large free neighborhood. -/
theorem erdos151_bounded_lone (h4 : G.CliqueFree 4) (hH : Erdos151.H n ≤ 13)
    (profile : (58 ≤ n ∧ ∀ v, (loneN G v).card ≤ 1) ∨
      (64 ≤ n ∧ ∀ v, (loneN G v).card ≤ 2) ∨
      (68 ≤ n ∧ ∀ v, (loneN G v).card ≤ 4)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_cases deg : ∀ v, G.degree v ≤ 12
  · have h : G.cliqueTransversalNumber ≤ n-13 := by
      rcases profile with ⟨hn,hl⟩ | ⟨hn,hl⟩ | ⟨hn,hl⟩
      · exact lone_degree_one G h4 deg hl hn
      · exact lone_degree_two G h4 deg hl hn
      · exact lone_degree_four G h4 deg hl hn
    omega
  · push Not at deg
    obtain ⟨x,hx⟩ := deg
    have h := neighborhood_bound G x
    omega

#print axioms erdos151_bounded_lone


/-- The 41-vertex R(4,6) bound restricted to maximum degree twelve. It follows
by counting two-step walks from a minimum-degree vertex and using R(4,4)≤18.
All degrees in the argument are taken within the selected 41 vertices. -/
theorem independent_six (h4 : G.CliqueFree 4) (hdeg : ∀ v, G.degree v ≤ 12)
    (W : Finset (Fin n)) (hW : 41 ≤ W.card) :
    ∃ S ⊆ W, S.card = 6 ∧ G.IsIndepSet S := by
  classical
  obtain ⟨V,hVW,hV⟩ := exists_subset_card_eq hW
  suffices witness G V 6 from by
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

/-- The degree-two exclusion covers every order in the registered 61–64 range. -/
theorem degree_two_from_61 (h4 : G.CliqueFree 4) (hH : Erdos151.H n ≤ 13)
    (hl : ∀ v, (loneN G v).card ≤ 2) (hn : 61 ≤ n) :
    G.cliqueTransversalNumber ≤ n-Erdos151.H n := by
  by_cases deg : ∀ v, G.degree v ≤ 12
  · by_cases h1 : ∀ v, (loneN G v).card ≤ 1
    · exact erdos151_bounded_lone G h4 hH (Or.inl ⟨by omega,h1⟩)
    push Not at h1
    obtain ⟨w,hw⟩ := h1
    have eq : (loneN G w).card = 2 := by have := hl w; omega
    obtain ⟨I,hi,hc,hp⟩ := star_prefix G (i := 1) h4 deg hl w (loneN G w) Subset.rfl (by rw [eq]; omega)
    rw [eq] at hc hp
    let W := (I ∪ I.biUnion (loneN G))ᶜ
    obtain ⟨T,hT,ht,ind⟩ := independent_six G h4 deg W (by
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
  · push Not at deg
    obtain ⟨x,hx⟩ := deg
    have h := neighborhood_bound G x
    omega

#print axioms independent_six
#print axioms degree_two_from_61

end CliqueLoneDegree
