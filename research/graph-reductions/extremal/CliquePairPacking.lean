import CliqueSampling

/-! Pairwise intersection corrections to finite clique-transversal bounds. -/

namespace CliqueSampling

open Finset SimpleGraph
open scoped BigOperators Classical
variable {n : ℕ}

private abbrev Sets (n : ℕ) := Finset (Finset (Fin n))
private abbrev samples (n s : ℕ) := (univ : Finset (Fin n)).powersetCard s
private abbrev f (n s a : ℕ) := (n-a).choose (s-a)
private abbrev Hits (T : Sets n) (U X : Finset (Fin n)) :=
  ∀ K ∈ T, K ⊆ U → ∃ v ∈ K, v ∈ X

private theorem count_sup (K : Finset (Fin n)) (s : ℕ) (hk : K.card ≤ s) :
    ((samples n s).filter (K ⊆ ·)).card = f n s K.card := by
  simpa using card_filter_powersetCard_subset K univ s (subset_univ _) hk

private theorem count_inside (T : Sets n) {a s : ℕ} (hsize : ∀ K ∈ T, K.card = a) (hs : a ≤ s) :
    ∑ U ∈ samples n s, (T.filter (· ⊆ U)).card = T.card * f n s a := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _K ∈ T, f n s a := by
      apply sum_congr rfl
      intro K hK
      rw [← card_filter, count_sup K s (by rw [hsize K hK]; exact hs), hsize K hK]
    _ = _ := by simp

private theorem single_hits (T : Sets n) (hne : ∀ K ∈ T, K.Nonempty) (U : Finset (Fin n)) :
    ∃ X, X.card ≤ (T.filter (· ⊆ U)).card ∧ Hits T U X := by
  classical
  let B := T.filter (· ⊆ U)
  let p (K : B) := (hne K.val (mem_filter.mp K.property).1).choose
  refine ⟨B.attach.image p, by simpa [B] using (card_image_le (s := B.attach) (f := p)), ?_⟩
  intro K hK hU
  let q : B := ⟨K,mem_filter.mpr ⟨hK,hU⟩⟩
  exact ⟨p q,(hne K hK).choose_spec,mem_image_of_mem _ (mem_attach B q)⟩

private theorem disjoint_pair_bound (T E : Sets n)
    (tri : ∀ K ∈ T, K.card = 3) (sides : ∀ K ∈ T, K.powersetCard 2 ⊆ E)
    (none : ¬ ∃ K ∈ T, ∃ L ∈ T, K ≠ L ∧ 2 ≤ (K ∩ L).card) :
    3*T.card ≤ E.card := by
  have hd : (T : Set (Finset (Fin n))).PairwiseDisjoint (fun K => K.powersetCard 2) := by
    intro K hK L hL hne
    apply Finset.disjoint_left.mpr
    intro A hA hB
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp hA
    have hb := (mem_powersetCard.mp hB).1
    have bound := card_le_card (subset_inter ha hb)
    exact none ⟨K,hK,L,hL,hne,by omega⟩
  have hsub : T.biUnion (fun K => K.powersetCard 2) ⊆ E := by
    intro A hA
    obtain ⟨K,hK,ha⟩ := mem_biUnion.mp hA
    exact sides K hK ha
  have bound := card_le_card hsub
  rw [card_biUnion hd] at bound
  have eq := sum_congr (s₁ := T) (s₂ := T) rfl (fun K hK =>
    show (K.powersetCard 2).card = 3 by rw [card_powersetCard, tri K hK]; decide)
  rw [eq] at bound
  simpa [Nat.mul_comm] using bound

private theorem sum_pair_activations {K L : Finset (Fin n)} {s : ℕ} (hs : 4 ≤ s)
    (hK : K.card = 3) (hL : L.card = 3) (hU : (K ∪ L).card = 4) :
    (∑ U ∈ samples n s, if K ⊆ U ∨ L ⊆ U then 1 else 0) + f n s 4 = 2*f n s 3 := by
  classical
  let S := samples n s
  let a := S.filter (K ⊆ ·)
  let b := S.filter (L ⊆ ·)
  have hu : S.filter (fun U => K ⊆ U ∨ L ⊆ U) = a ∪ b := by ext; simp [a,b]; tauto
  have hi : S.filter (fun U => K ∪ L ⊆ U) = a ∩ b := by ext; simp [a,b, Finset.union_subset_iff]; tauto
  have ha : a.card = f n s 3 := by simpa [a,S,hK] using count_sup K s (by omega)
  have hb : b.card = f n s 3 := by simpa [b,S,hL] using count_sup L s (by omega)
  have hc : (a ∩ b).card = f n s 4 := by
    rw [← hi]
    simpa [S,hU] using count_sup (K ∪ L) s (by omega)
  have h := card_union_add_card_inter a b
  rw [ha,hb,hc] at h
  rw [← card_filter]
  change (S.filter _).card + _ = _
  rw [hu]
  omega

/-- Pair triangles sharing an edge until the uncoupled triangles have disjoint side
sets. The charge for a pair is exactly that of two triangles minus their joint event. -/
private theorem pack (T E : Sets n) (s : ℕ) (hs : 4 ≤ s)
    (tri : ∀ K ∈ T, K.card = 3) (sides : ∀ K ∈ T, K.powersetCard 2 ⊆ E) :
    ∃ (pairs single : ℕ) (cost : Finset (Fin n) → ℕ),
      T.card = 2*pairs + single ∧ 3*single ≤ E.card ∧
      (∀ U, ∃ X, X.card ≤ cost U ∧ Hits T U X) ∧
      (∑ U ∈ samples n s, cost U) + pairs * f n s 4 = T.card * f n s 3 := by
  classical
  induction T using Finset.strongInductionOn
  rename_i T ih
  by_cases h : ∃ K ∈ T, ∃ L ∈ T, K ≠ L ∧ 2 ≤ (K ∩ L).card
  · obtain ⟨K,hK,L,hL,hne,hshare⟩ := h
    let rest := (T.erase K).erase L
    have hss : rest ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
    have hlt : rest ⊂ T := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hK)
    obtain ⟨p,u,c,hpu,heu,repair,eq⟩ := ih rest hlt (fun Z hZ => tri Z (hss hZ))
      (fun Z hZ => sides Z (hss hZ))
    have hkc := tri K hK
    have hlc := tri L hL
    have hint : (K ∩ L).card < 3 := by
      have hsubset : K ∩ L ⊂ K := by
        refine ssubset_of_subset_of_ne inter_subset_left ?_
        intro he
        have hkL : K ⊆ L := he ▸ inter_subset_right
        exact hne (eq_of_subset_of_card_le hkL (by omega))
      simpa [hkc] using card_lt_card hsubset
    have hun : (K ∪ L).card = 4 := by have h := card_union_add_card_inter K L; omega
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (K ∩ L).card by omega)
    have rc : rest.card + 2 = T.card := by
      have hmem : L ∈ T.erase K := mem_erase.mpr ⟨hne.symm,hL⟩
      have e1 := card_erase_add_one hmem
      have e2 := card_erase_add_one hK
      unfold rest
      omega
    let extra (U : Finset (Fin n)) : ℕ := if K ⊆ U ∨ L ⊆ U then 1 else 0
    refine ⟨p+1,u, fun U => c U + extra U, by omega, heu, ?_, ?_⟩
    · intro U
      obtain ⟨X,hX,hits⟩ := repair U
      by_cases active : K ⊆ U ∨ L ⊆ U
      · refine ⟨insert v X, ?_, ?_⟩
        · have hc := card_insert_le v X
          simp [extra,active]
          omega
        · intro Z hZ hz
          by_cases zK : Z = K
          · exact ⟨v,zK ▸ (mem_inter.mp hv).1,mem_insert_self _ _⟩
          by_cases zL : Z = L
          · exact ⟨v,zL ▸ (mem_inter.mp hv).2,mem_insert_self _ _⟩
          obtain ⟨x,hx,hx'⟩ := hits Z (by simp [rest,zK,zL,hZ]) hz
          exact ⟨x,hx,mem_insert_of_mem hx'⟩
      · refine ⟨X,by simpa [extra,active] using hX, ?_⟩
        intro Z hZ hz
        have zK : Z ≠ K := fun eq => active (Or.inl (eq ▸ hz))
        have zL : Z ≠ L := fun eq => active (Or.inr (eq ▸ hz))
        exact hits Z (by simp [rest,zK,zL,hZ]) hz
    · have joint := sum_pair_activations hs hkc hlc hun
      change (∑ U ∈ samples n s, extra U) + _ = _ at joint
      rw [sum_add_distrib, Nat.add_mul, one_mul, ← rc, Nat.add_mul]
      omega
  · refine ⟨0,T.card,fun U => (T.filter (· ⊆ U)).card,by simp,
      disjoint_pair_bound T E tri sides h,?_,by simp [count_inside T tri (by omega : 3 ≤ s)]⟩
    intro U
    exact single_hits T (fun K hK => card_pos.mp (by rw [tri K hK]; decide)) U


/-- Pairing corrects linear triangle counts even when some graph edges are lone.
Here `p` counts disjoint pairs of triangles; their vertices need not be disjoint
across pairs. The residual triangles use three distinct graph edges apiece. -/
theorem pair_corrected (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4) (s : ℕ) (hs : 4 ≤ s) :
    ∃ p u : ℕ, countSize G 3 = 2*p+u ∧ 3*u ≤ G.edgeFinset.card ∧
      n.choose s * G.cliqueTransversalNumber + p * (n-4).choose (s-4) ≤
      n.choose s * (n-s) + countSize G 2 * (n-2).choose (s-2) +
      countSize G 3 * (n-3).choose (s-3) := by
  classical
  let T := (big G).filter fun K => K.card = 3
  let L := (big G).filter fun K => K.card = 2
  let E := G.edgeFinset.image Sym2.toFinset
  have tri : ∀ K ∈ T, K.card = 3 := fun _ h => (mem_filter.mp h).2
  have lon : ∀ K ∈ L, K.card = 2 := fun _ h => (mem_filter.mp h).2
  have sides (K) (hK : K ∈ T) : K.powersetCard 2 ⊆ E := by
    have hbig : G.IsBigMaximalClique K := (mem_filter.mp (mem_filter.mp hK).1).2
    intro B hB
    obtain ⟨hb,hsz⟩ := mem_powersetCard.mp hB
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hsz
    have hedge : s(a,b) ∈ G.edgeFinset :=
      G.mem_edgeFinset.mpr (hbig.1.1 (hb (by simp)) (hb (by simp)) hab)
    exact mem_image.mpr ⟨s(a,b),hedge,Sym2.toFinset_mk_eq⟩
  obtain ⟨p,u,c,hpu,heu,repair,hcost⟩ := pack T E s hs tri sides
  refine ⟨p,u,hpu,heu.trans card_image_le,?_⟩
  have per (U : Finset (Fin n)) :
      G.cliqueTransversalNumber ≤ n - U.card + (L.filter (· ⊆ U)).card + c U := by
    obtain ⟨X,hX,hxt⟩ := repair U
    obtain ⟨Y,hY,hyl⟩ := single_hits L (fun K hK => card_pos.mp (by rw [lon K hK]; decide)) U
    have transv : G.IsCliqueTransversal ((Uᶜ ∪ Y) ∪ X) := by
      intro K hK
      by_cases hS : K ⊆ U
      · have hm : K ∈ big G := mem_filter.mpr ⟨mem_univ _,hK⟩
        have cle : K.card < 4 := by
          by_contra! h
          exact (SimpleGraph.CliqueFree.mono h h4) K ⟨hK.1.1,rfl⟩
        have clo := hK.2
        by_cases hl : K.card = 2
        · obtain ⟨v,hv,hvy⟩ := hyl K (mem_filter.mpr ⟨hm,hl⟩) hS
          exact ⟨v,hv, mem_union_left _ (mem_union_right _ hvy)⟩
        · obtain ⟨v,hv,hvx⟩ := hxt K (mem_filter.mpr ⟨hm,by omega⟩) hS
          exact ⟨v,hv,mem_union_right _ hvx⟩
      · obtain ⟨v,hv,hout⟩ := not_subset.mp hS
        exact ⟨v,hv,mem_union_left _ (mem_union_left _ (mem_compl.mpr hout))⟩
    have hbound : G.cliqueTransversalNumber ≤ ((Uᶜ ∪ Y) ∪ X).card := Nat.sInf_le ⟨_,transv,rfl⟩
    have h1 := card_union_le (Uᶜ ∪ Y) X
    have h2 := card_union_le Uᶜ Y
    rw [card_compl,Fintype.card_fin] at h2
    omega
  have b := sum_le_sum (s := samples n s) (fun U _ => per U)
  have he : ∑ U ∈ samples n s, (n-U.card) = n.choose s * (n-s) := by
    calc
      _ = ∑ _U ∈ samples n s, (n - s) := sum_congr rfl fun _ hu => congrArg (n-·) (mem_powersetCard.mp hu).2
      _ = _ := by simp
  rw [sum_add_distrib, sum_add_distrib, he, count_inside L lon (by omega)] at b
  simp only [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul] at b
  change n.choose s * G.cliqueTransversalNumber + p*f n s 4 ≤
    n.choose s * (n-s) + L.card*f n s 2 + T.card*f n s 3
  omega

/-- With no lone edges and maximum degree at most twelve, the pair correction
raises the mandatory number of triangles at order 64 from 307 to 330. -/
theorem order64_triangle_density (G : SimpleGraph (Fin 64)) (h4 : G.CliqueFree 4)
    (bad : 51 < G.cliqueTransversalNumber) (hlone : countSize G 2 = 0)
    (hdeg : ∀ v, G.degree v ≤ 12) : 330 ≤ countSize G 3 := by
  obtain ⟨p,u,ht,hu,h⟩ := pair_corrected G h4 17 (by decide)
  have d := sum_le_sum (s := (univ : Finset (Fin 64))) (fun v _ => hdeg v)
  rw [G.sum_degrees_eq_twice_card_edges] at d
  norm_num at d
  rw [hlone] at h
  norm_num [Nat.choose] at h
  omega

#print axioms pair_corrected
#print axioms order64_triangle_density

end CliqueSampling
