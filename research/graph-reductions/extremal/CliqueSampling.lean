import FormalConjectures.ErdosProblems.«151»
import Mathlib

/-! Uniform fixed-size sampling bounds for the transversal of the nontrivial maximal cliques.
The arguments count finite sets with integer arithmetic. -/
namespace CliqueSampling
open Finset SimpleGraph
open scoped BigOperators Classical
variable {n : ℕ} (G : SimpleGraph (Fin n))

noncomputable def big : Finset (Finset (Fin n)) := univ.filter G.IsBigMaximalClique

private theorem cover_le (T : Finset (Fin n)) (h : G.IsCliqueTransversal T) :
    G.cliqueTransversalNumber ≤ T.card := Nat.sInf_le ⟨T,h,rfl⟩

/-- A repair group consists of cliques sharing a single pivot; only one deletion is
needed when one or more members of the group lie wholly inside the sample. -/
theorem pivot_repair {I : Type*} [Fintype I] (pivot : I → Fin n)
    (group : I → Finset (Finset (Fin n)))
    (contains : ∀ i K, K ∈ group i → pivot i ∈ K)
    (covers : ∀ K, G.IsBigMaximalClique K → ∃ i, K ∈ group i)
    (U : Finset (Fin n)) :
    G.cliqueTransversalNumber ≤ n - U.card +
      (univ.filter fun i => ∃ K ∈ group i, K ⊆ U).card := by
  classical
  let active := univ.filter fun i => ∃ K ∈ group i, K ⊆ U
  let T := Uᶜ ∪ active.image pivot
  have ht : G.IsCliqueTransversal T := by
    intro K hK
    by_cases hs : K ⊆ U
    · obtain ⟨i,hi⟩ := covers K hK
      exact ⟨pivot i,contains i K hi, mem_union_right _ (mem_image_of_mem _
        (mem_filter.mpr ⟨mem_univ _,K,hi,hs⟩))⟩
    · obtain ⟨v,hv,hout⟩ := not_subset.mp hs
      exact ⟨v,hv,mem_union_left _ (mem_compl.mpr hout)⟩
  calc
    _ ≤ T.card := cover_le G _ ht
    _ ≤ Uᶜ.card + (active.image pivot).card := card_union_le _ _
    _ ≤ _ := by simpa [active, card_compl] using Nat.add_le_add_left (card_image_le (s := active) (f := pivot)) Uᶜ.card

theorem singleton_repair (U : Finset (Fin n)) :
    G.cliqueTransversalNumber ≤ n - U.card + ((big G).filter (· ⊆ U)).card := by
  classical
  let B := (big G).filter (· ⊆ U)
  have ne (K : B) : K.val.Nonempty := by
    have hk : K.val ∈ big G := (mem_filter.mp K.property).1
    exact card_pos.mp (by have h := (mem_filter.mp hk).2.2; omega)
  let T := Uᶜ ∪ B.attach.image (fun K => (ne K).choose)
  have ht : G.IsCliqueTransversal T := by
    intro K hK
    by_cases hs : K ⊆ U
    · have hm : K ∈ B := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hK⟩,hs⟩
      let w : B := ⟨K, hm⟩
      exact ⟨(ne w).choose,(ne w).choose_spec, mem_union_right _ (mem_image_of_mem _ (mem_attach _ w))⟩
    · obtain ⟨v,hv,hout⟩ := not_subset.mp hs
      exact ⟨v,hv,mem_union_left _ (mem_compl.mpr hout)⟩
  calc
    _ ≤ T.card := cover_le G _ ht
    _ ≤ Uᶜ.card + (B.attach.image _).card := card_union_le _ _
    _ ≤ _ := by simpa [B, card_compl] using Nat.add_le_add_left (card_image_le (s := B.attach) (f := fun K => (ne K).choose)) Uᶜ.card

private theorem count_samples (s : ℕ) (K : Finset (Fin n)) (hk : K.card ≤ s) :
    ((univ.powersetCard s).filter (K ⊆ ·)).card = (n - K.card).choose (s - K.card) := by
  simpa using card_filter_powersetCard_subset K univ s (subset_univ _) hk

theorem alteration (s : ℕ) (hk : ∀ K ∈ big G, K.card ≤ s) :
    n.choose s * G.cliqueTransversalNumber ≤ n.choose s * (n-s) +
      ∑ K ∈ big G, (n - K.card).choose (s - K.card) := by
  classical
  let S := (univ : Finset (Fin n)).powersetCard s
  have hcounts : ∑ U ∈ S, ((big G).filter (· ⊆ U)).card =
      ∑ K ∈ big G, (n - K.card).choose (s - K.card) := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro K hK
    rw [← card_filter]
    exact count_samples s K (hk K hK)
  have h := sum_le_sum (s := S) (fun U hU => singleton_repair G U)
  have hcard {U} (hu : U ∈ S) : U.card = s := (mem_powersetCard.mp hu).2
  calc
    _ = ∑ _U ∈ S, G.cliqueTransversalNumber := by simp [S]
    _ ≤ _ := h
    _ = _ := by
      rw [sum_add_distrib, hcounts]
      congr 1
      exact (sum_congr rfl (fun U hu => congrArg (n - ·) (hcard hu))).trans (by simp [S])


/-- Number of maximal cliques of size k. For a K4-free graph k=2 counts exactly
the edges in no triangle, while k=3 counts all triangles. -/
noncomputable def countSize (k : ℕ) := ((big G).filter (fun K => K.card = k)).card

private theorem size_cases (h4 : G.CliqueFree 4) {K : Finset (Fin n)} (hK : K ∈ big G) :
    K.card = 2 ∨ K.card = 3 := by
  have h := (mem_filter.mp hK).2
  have hlo := h.2
  have hlt : K.card < 4 := by
    by_contra! hle
    obtain ⟨S,hs,he⟩ := exists_subset_card_eq hle
    exact h4 S ⟨h.1.1.subset (by exact_mod_cast hs),he⟩
  omega

theorem k4free_alteration (s : ℕ) (hs : 3 ≤ s) (h4 : G.CliqueFree 4) :
    n.choose s * G.cliqueTransversalNumber ≤ n.choose s * (n - s) +
      countSize G 2 * (n-2).choose (s-2) + countSize G 3 * (n-3).choose (s-3) := by
  have h := alteration G s (fun K hK => by rcases size_cases G h4 hK with he | he <;> omega)
  have identity :
      ∑ K ∈ big G, (n - K.card).choose (s-K.card) =
        countSize G 2 * (n-2).choose (s-2) + countSize G 3 * (n-3).choose (s-3) := by
    classical
    unfold countSize
    simp only [card_filter, sum_mul, ite_mul, one_mul, zero_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro K hK
    rcases size_cases G h4 hK with he | he <;> simp [he]
  rw [identity, ← Nat.add_assoc] at h
  exact h

/-- At order 64, a counterexample with H(64) = 13 has a quantitative tradeoff
between its lone edges and its triangles. -/
theorem order64_density (G : SimpleGraph (Fin 64)) (h4 : G.CliqueFree 4)
    (bad : 51 < G.cliqueTransversalNumber) :
    4596 ≤ 62 * countSize G 2 + 15 * countSize G 3 := by
  have h := k4free_alteration G 17 (by decide) h4
  norm_num [Nat.choose] at h
  omega


/-- Simultaneous repairs across triangles sharing an anchor. For every anchor A
and page set P, the family consists of the cliques A ∪ {p} for p ∈ P. A sample
pays for an entire family just when it contains A and at least one page.
Singleton-page families allow arbitrary lone edges. -/
theorem book_sampling {I : Type*} [Fintype I]
    (A P : I → Finset (Fin n)) (s : ℕ)
    (ane : ∀ i, (A i).Nonempty) (asmall : ∀ i, (A i).card ≤ s)
    (disj : ∀ i, Disjoint (A i) (P i))
    (covered : ∀ K, G.IsBigMaximalClique K → ∃ i, ∃ v ∈ P i, K = insert v (A i)) :
    n.choose s * G.cliqueTransversalNumber ≤ n.choose s * (n-s) +
      ∑ i, ((n - (A i).card).choose (s - (A i).card) -
        (n - (P i).card - (A i).card).choose (s - (A i).card)) := by
  classical
  let S := (univ : Finset (Fin n)).powersetCard s
  let on_ (i : I) (U : Finset (Fin n)) := A i ⊆ U ∧ ¬ Disjoint (P i) U
  have repair (U : Finset (Fin n)) :
      G.cliqueTransversalNumber ≤ n - U.card + (univ.filter (fun i => on_ i U)).card := by
    let group (i : I) := (P i).image (fun v => insert v (A i))
    have h := pivot_repair G (fun i => (ane i).choose) group
      (by rintro i K hK; obtain ⟨v,_,rfl⟩ := mem_image.mp hK
          exact mem_insert_of_mem (ane i).choose_spec)
      (by
        intro K hK
        obtain ⟨i,v,hv,rfl⟩ := covered K hK
        exact ⟨i,mem_image_of_mem _ hv⟩) U
    convert h using 2
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, group, exists_mem_image, insert_subset_iff,
      on_, Finset.not_disjoint_iff]
    grind
  have freq (i : I) :
      (S.filter (on_ i)).card =
        (n - (A i).card).choose (s - (A i).card) -
        (n - (P i).card - (A i).card).choose (s - (A i).card) := by
    let sup := S.filter (A i ⊆ ·)
    let quiet := (((P i)ᶜ.powersetCard s).filter (A i ⊆ ·))
    have qsub : quiet ⊆ sup := by
      intro U hU
      obtain ⟨ha,hb⟩ := mem_filter.mp hU
      obtain ⟨_,hc⟩ := mem_powersetCard.mp ha
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,hb⟩
    have diff : S.filter (on_ i) = sup \ quiet := by
      ext U
      simp only [S, sup, quiet, mem_filter, mem_sdiff, mem_powersetCard, subset_univ,
        true_and, on_]
      have eq : U ⊆ (P i)ᶜ ↔ Disjoint (P i) U := by
        rw [disjoint_comm, disjoint_iff_inter_eq_empty]
        simp [Finset.subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty]
      tauto
    rw [diff, card_sdiff_of_subset qsub]
    have ha : A i ⊆ (P i)ᶜ := by
      intro x hx
      exact mem_compl.mpr (Finset.disjoint_left.mp (disj i) hx)
    have hsup := count_samples s (A i) (asmall i)
    have hquiet := card_filter_powersetCard_subset (A i) (P i)ᶜ s ha (asmall i)
    simp only [sup, quiet, S, hsup, hquiet, card_compl, Fintype.card_fin]
  have hcount : ∑ U ∈ S, (univ.filter fun i => on_ i U).card = ∑ i, (S.filter (on_ i)).card := by
    simp only [card_filter]
    rw [sum_comm]
  have hsum := sum_le_sum (s := S) (fun U _ => repair U)
  calc
    _ = ∑ _U ∈ S, G.cliqueTransversalNumber := by simp [S]
    _ ≤ _ := hsum
    _ = _ := by
      rw [sum_add_distrib, hcount]
      simp_rw [freq]
      congr 1
      exact (sum_congr rfl (fun U (hu : U ∈ S) =>
        congrArg (n - ·) (mem_powersetCard.mp hu).2)).trans (by simp [S])

end CliqueSampling
