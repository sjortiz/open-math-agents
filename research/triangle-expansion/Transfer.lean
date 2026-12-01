import OMAStatements.S_arxiv_2504_19201

/-! Pull parity subgraph covers through a map which is bijective on each incident star. -/
open OMA.S_arxiv_2504_19201
namespace TriangleTransfer

variable {n m a b : ℕ}

/-- An edge map which identifies every incident star of G with a star of the given table. -/
def HasStarMap (G : Graph (Fin n) (Fin m)) (star : Fin a → Finset (Fin b)) : Prop :=
  ∃ (φ : Fin m → Fin b) (c : Fin n → Fin a), ∀ v ∈ G.vertexSet,
    φ '' G.incidenceSet v = ↑(star (c v)) ∧ Set.InjOn φ (G.incidenceSet v)

/-- Restricting the pullback to actual edges handles unused indices in the multigraph encoding. -/
private def pull (G : Graph (Fin n) (Fin m)) (φ : Fin m → Fin b)
    (use : Fin 4 → Fin b → Bool) (i : Fin 4) : Set (Fin m) :=
  {e | e ∈ G.edgeSet ∧ use i (φ e) = true}

private lemma degree_pull (G : Graph (Fin n) (Fin m)) (φ : Fin m → Fin b)
    (use : Fin 4 → Fin b → Bool) (i : Fin 4) (v : Fin n) (T : Finset (Fin b))
    (im : φ '' G.incidenceSet v = ↑T) (inj : Set.InjOn φ (G.incidenceSet v)) :
    degreeIn G (pull G φ use i) v = (T.filter (fun e => use i e = true)).card := by
  classical
  have image : φ '' (G.incidenceSet v ∩ pull G φ use i) =
      ↑(T.filter (fun e => use i e = true)) := by
    ext j
    constructor
    · rintro ⟨e, ⟨he, _, hu⟩, rfl⟩
      have hT : φ e ∈ (T : Set (Fin b)) := im ▸ Set.mem_image_of_mem φ he
      exact Finset.mem_filter.mpr ⟨hT, hu⟩
    · intro hj
      obtain ⟨hj, huse⟩ := Finset.mem_filter.mp hj
      obtain ⟨e, he, rfl⟩ : j ∈ φ '' G.incidenceSet v := im.symm ▸ hj
      exact ⟨e, ⟨he, G.incidenceSet_subset_edgeSet v he, huse⟩, rfl⟩
  unfold degreeIn
  rw [← (inj.mono (Set.inter_subset_left (s := G.incidenceSet v) (t := pull G φ use i))).ncard_image,
    image, Set.ncard_coe_finset]

private lemma degree_outside (G : Graph (Fin n) (Fin m)) (J : Set (Fin m))
    (v : Fin n) (hv : v ∉ G.vertexSet) : degreeIn G J v = 0 := by
  have h : G.incidenceSet v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ he =>
    hv (Graph.Inc.vertex_mem he)
  simp [degreeIn, h]

/-- The four parity subgraphs and edge multiplicities in the registered conjecture. -/
def IsParityCover (G : Graph (Fin n) (Fin m)) (J : Fin 4 → Set (Fin m)) : Prop :=
  (∀ i, J i ⊆ G.edgeSet) ∧
  (∀ i, ∀ v ∈ G.vertexSet, Odd (degreeIn G (J i) v)) ∧
  (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2)

theorem pull_parity_cover (G : Graph (Fin n) (Fin m)) (star : Fin a → Finset (Fin b))
    (φ : Fin m → Fin b) (c : Fin n → Fin a)
    (h : ∀ v ∈ G.vertexSet, φ '' G.incidenceSet v = ↑(star (c v)) ∧
      Set.InjOn φ (G.incidenceSet v)) (use : Fin 4 → Fin b → Bool)
    (odd : ∀ i w, Odd ((star w).filter fun e => use i e = true).card)
    (cover : ∀ e, (∃ i, use i e = true) ∧
      (Finset.univ.filter fun i => use i e = true).card ≤ 2) :
    ∃ J, IsParityCover G J ∧
      (∀ i, ∀ v ∈ G.vertexSet, degreeIn G (J i) v =
        ((star (c v)).filter fun e => use i e = true).card) := by
  classical
  have deg (i : Fin 4) (v : Fin n) (hv : v ∈ G.vertexSet) :=
    degree_pull G φ use i v (star (c v)) (h v hv).1 (h v hv).2
  refine ⟨pull G φ use, ⟨fun _ _ he => he.1, ?_, ?_⟩, deg⟩
  · intro i v hv
    rw [deg i v hv]
    exact odd i (c v)
  · intro e he
    obtain ⟨⟨i, hi⟩, count⟩ := cover (φ e)
    refine ⟨⟨i, he, hi⟩, ?_⟩
    have hs : {i : Fin 4 | e ∈ pull G φ use i} =
        ↑(Finset.univ.filter (fun i => use i (φ e) = true)) := by
      ext i
      simp [pull, he]
    rw [hs, Set.ncard_coe_finset]
    exact count

/-- The exact conclusion of Conjecture 8 in the finite multigraph encoding. -/
def ExpansionBound (G : Graph (Fin n) (Fin m)) : Prop :=
  ∃ J, IsParityCover G J ∧ 10 * {v : Fin n | ∃ i, degreeIn G (J i) v = 3}.ncard ≤ G.vertexSet.ncard

private theorem small_fibre (S : Set (Fin n)) (c : Fin n → Fin 10) :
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

/-- A family of templates, each confined to one chosen target vertex, costs at most one tenth. -/
theorem of_templates (G : Graph (Fin n) (Fin m)) (star : Fin 10 → Finset (Fin b))
    (col : HasStarMap G star) (use : Fin 10 → Fin 4 → Fin b → Bool)
    (odd : ∀ z i w, Odd ((star w).filter fun e => use z i e = true).card)
    (defect : ∀ z i w, ((star w).filter fun e => use z i e = true).card = 3 → w = z)
    (cover : ∀ z e, (∃ i, use z i e = true) ∧
      (Finset.univ.filter fun i => use z i e = true).card ≤ 2) : ExpansionBound G := by
  obtain ⟨φ, c, h⟩ := col
  obtain ⟨z, small⟩ := small_fibre G.vertexSet c
  obtain ⟨J, hj, deg⟩ := pull_parity_cover G star φ c h (use z) (odd z) (cover z)
  refine ⟨J, hj, le_trans (Nat.mul_le_mul_left 10 (Set.ncard_le_ncard ?_)) small⟩
  rintro v ⟨i, hi⟩
  by_cases hv : v ∈ G.vertexSet
  · exact ⟨hv, defect z i (c v) ((deg i v hv).symm.trans hi)⟩
  · simp [degree_outside G (J i) v hv] at hi

/-- Four true perfect matchings cover a whole star-colourable class with no expansions. -/
theorem of_four_matchings (G : Graph (Fin n) (Fin m)) (star : Fin a → Finset (Fin b))
    (col : HasStarMap G star) (use : Fin 4 → Fin b → Bool)
    (degree : ∀ i w, ((star w).filter fun e => use i e = true).card = 1)
    (cover : ∀ e, (∃ i, use i e = true) ∧
      (Finset.univ.filter fun i => use i e = true).card ≤ 2) :
    ∃ J, IsParityCover G J ∧ (∀ i, ∀ v ∈ G.vertexSet, degreeIn G (J i) v = 1) ∧
      {v : Fin n | ∃ i, degreeIn G (J i) v = 3} = ∅ := by
  obtain ⟨φ, c, h⟩ := col
  obtain ⟨J, hj, deg⟩ := pull_parity_cover G star φ c h use (fun i w => by
    rw [degree i w]; decide) cover
  have one (i : Fin 4) (v : Fin n) (hv : v ∈ G.vertexSet) := (deg i v hv).trans (degree i (c v))
  refine ⟨J, hj, one, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro v ⟨i, hi⟩
  by_cases hv : v ∈ G.vertexSet
  · simp [one i v hv] at hi
  · simp [degree_outside G (J i) v hv] at hi
end TriangleTransfer
#print axioms TriangleTransfer.of_templates
#print axioms TriangleTransfer.of_four_matchings
