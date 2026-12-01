import OMAStatements.S_arxiv_2504_19201

/-!
# Triangle expansions via the ten stars of the Petersen graph

Mazzuoccolo and Mkrtchyan, arXiv:2504.19201, Theorem 6 and Corollary 2, imply
the bound for Petersen-colourable graphs. This reduction uses four parity
subgraphs directly. Their edges are pulled back along local star bijections,
extending the matching pullback of sjortiz in Berge–Fulkerson PR 162972.
Choosing a least frequent target vertex confines every defect to at most
one tenth of the graph. A cover by four perfect matchings costs zero.

H1 concerns only the ten vertices and fifteen edges of the Petersen graph.
Its vertices are the two-subsets of a five-set in binary order and its edges
are the disjoint pairs in lexicographic order. H2 concerns graphs outside the
Petersen-colourable and four-perfect-matching cases. Four matchings already
cover the 52-vertex counterexample to universal Petersen colourability.
-/
namespace OMA.R_arxiv_2504_19201_R2
open OMA.S_arxiv_2504_19201

private lemma outside {n m : ℕ} (G : Graph (Fin n) (Fin m)) (J : Set (Fin m)) (v : Fin n)
    (hv : v ∉ G.vertexSet) : degreeIn G J v = 0 := by
  have empty : G.incidenceSet v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ he =>
    hv (Graph.Inc.vertex_mem he)
  simp [degreeIn, empty]

private theorem small_fibre {n : ℕ} (S : Set (Fin n)) (c : Fin n → Fin 10) :
    ∃ z, 10 * {v | v ∈ S ∧ c v = z}.ncard ≤ S.ncard := by
  classical
  let s := S.toFinset
  have lt : s.card < (Finset.univ : Finset (Fin 10)).card * (s.card / 10 + 1) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨z, _, hz⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul (f := c) lt
  refine ⟨z, ?_⟩
  have H : {v | v ∈ S ∧ c v = z} = ↑(s.filter fun v => c v = z) := by
    ext v
    simp [s]
  rw [H, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card']
  change 10 * (s.filter fun v => c v = z).card ≤ s.card
  omega

/-- For any prescribed Petersen vertex, confine the unique defect to that vertex. -/
def H1 : Prop :=
  let star : Fin 10 → Finset (Fin 15) := ![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {6, 9, 10}, {3, 11, 12}, {0, 13, 14}, {7, 11, 13}, {4, 9, 14}, {1, 10, 12}, {2, 5, 8}]
  ∀ z : Fin 10, ∃ U : Fin 4 → Finset (Fin 15),
    (∀ i w, ((star w) ∩ U i).card = if w = z ∧ i = 0 then 3 else 1) ∧
    ∀ e, (∃ i, e ∈ U i) ∧ (Finset.univ.filter fun i => e ∈ U i).card ≤ 2

/-- The remaining graphs admit neither a Petersen colouring nor four covering perfect matchings. -/
def H2 : Prop :=
  let star : Fin 10 → Finset (Fin 15) := ![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {6, 9, 10}, {3, 11, 12}, {0, 13, 14}, {7, 11, 13}, {4, 9, 14}, {1, 10, 12}, {2, 5, 8}]
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
    (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
    (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
    Bridgeless G →
    (¬ (∃ (φ : Fin m → Fin 15) (c : Fin n → Fin 10), ∀ v ∈ G.vertexSet,
        φ '' G.incidenceSet v = ↑(star (c v)) ∧ Set.InjOn φ (G.incidenceSet v))) →
    (¬ (∃ J : Fin 4 → Set (Fin m), (∀ i, J i ⊆ G.edgeSet) ∧
        (∀ i, ∀ v ∈ G.vertexSet, degreeIn G (J i) v = 1) ∧
        ∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2)) →
    ∃ J : Fin 4 → Set (Fin m), (∀ i, J i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Odd (degreeIn G (J i) v)) ∧
      (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
      10 * {v : Fin n | ∃ i, degreeIn G (J i) v = 3}.ncard ≤ G.vertexSet.ncard

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_19201.main := by
  classical
  intro cert residual n m G loops cubic bridge
  let star : Fin 10 → Finset (Fin 15) := ![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {6, 9, 10}, {3, 11, 12}, {0, 13, 14}, {7, 11, 13}, {4, 9, 14}, {1, 10, 12}, {2, 5, 8}]
  by_cases four : (∃ J : Fin 4 → Set (Fin m), (∀ i, J i ⊆ G.edgeSet) ∧
        (∀ i, ∀ v ∈ G.vertexSet, degreeIn G (J i) v = 1) ∧
        ∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2)
  · obtain ⟨J, sub, ones, cover⟩ := four
    refine ⟨J, sub, fun i v hv => by rw [ones i v hv]; decide, cover, ?_⟩
    have empty : {v : Fin n | ∃ i, degreeIn G (J i) v = 3} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro v ⟨i,hi⟩
      by_cases hv : v ∈ G.vertexSet
      · simp [ones i v hv] at hi
      · simp [outside G (J i) v hv] at hi
    simp [empty]
  by_cases colored : (∃ (φ : Fin m → Fin 15) (c : Fin n → Fin 10), ∀ v ∈ G.vertexSet,
        φ '' G.incidenceSet v = ↑(star (c v)) ∧ Set.InjOn φ (G.incidenceSet v))
  · obtain ⟨φ,c,h⟩ := colored
    obtain ⟨z,small⟩ := small_fibre G.vertexSet c
    obtain ⟨U, sizes, coverage⟩ := cert z
    change ∀ i w, ((star w) ∩ U i).card = if w = z ∧ i = 0 then 3 else 1 at sizes
    let J (i : Fin 4) : Set (Fin m) := {e | e ∈ G.edgeSet ∧ φ e ∈ U i}
    have deg (v : Fin n) (hv : v ∈ G.vertexSet) (i : Fin 4) :
        degreeIn G (J i) v = if c v = z ∧ i = 0 then 3 else 1 := by
      obtain ⟨im,inj⟩ := h v hv
      have image : φ '' (G.incidenceSet v ∩ J i) = ↑(star (c v) ∩ U i) := by
        ext j
        constructor
        · rintro ⟨e,⟨he,_,hu⟩,rfl⟩
          have hm : φ e ∈ (star (c v) : Set (Fin 15)) := im ▸ Set.mem_image_of_mem φ he
          exact Finset.mem_inter.mpr ⟨hm, hu⟩
        · intro hj
          obtain ⟨hm,hu⟩ := Finset.mem_inter.mp hj
          obtain ⟨e, he, rfl⟩ : j ∈ φ '' G.incidenceSet v := im.symm ▸ hm
          exact ⟨e,⟨he,G.incidenceSet_subset_edgeSet v he,hu⟩,rfl⟩
      unfold degreeIn
      rw [← (inj.mono (Set.inter_subset_left (s := G.incidenceSet v) (t := J i))).ncard_image,
        image, Set.ncard_coe_finset, sizes]
    refine ⟨J, fun _ _ he => he.1, ?_, ?_, ?_⟩
    · intro i v hv
      rw [deg v hv i]
      split <;> decide
    · intro e he
      obtain ⟨⟨i,hi⟩, bound⟩ := coverage (φ e)
      refine ⟨⟨i, he, hi⟩, ?_⟩
      have eq : {i : Fin 4 | e ∈ J i} = ↑(Finset.univ.filter (fun i => φ e ∈ U i)) := by
        ext i
        simp [J,he]
      simpa only [eq, Set.ncard_coe_finset] using bound
    · refine le_trans (Nat.mul_le_mul_left 10 (Set.ncard_le_ncard ?_)) small
      rintro v ⟨i, hi⟩
      by_cases hv : v ∈ G.vertexSet
      · refine ⟨hv, ?_⟩
        rw [deg v hv i] at hi
        split at hi
        · exact (by assumption : c v = z ∧ i = 0).1
        · contradiction
      · simp [outside G (J i) v hv] at hi
  · exact residual n m G loops cubic bridge colored four

end OMA.R_arxiv_2504_19201_R2
