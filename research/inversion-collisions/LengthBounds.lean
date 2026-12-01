import Collision

/-! Uniform bounds on the mass of small sets of outputs, including short bitstrings. -/

namespace PnpRandomGuess

open Finset Turing ComplexityTheory

/-- The sum of fibre masses is the uniform probability of the corresponding output event. -/
theorem sum_mass_eq_event (f : Word → Word) (n : ℕ) (S : Finset Word) :
    (∑ y ∈ S, mass f n y) =
      (((univ.filter fun x : Fin n → Bool => f (List.ofFn x) ∈ S).card : ℚ)) / (2 : ℚ) ^ n := by
  rw [show (∑ y ∈ S, mass f n y) =
      ((∑ y ∈ S, (fibre f n y).card : ℕ) : ℚ) / (2 : ℚ) ^ n by
    simp only [mass, Nat.cast_sum, sum_div]]
  congr 1
  exact_mod_cast sum_card_fiberwise_eq_card_filter (s := (univ : Finset (Fin n → Bool)))
    (t := S) (g := fun x => f (List.ofFn x))

/-- The total output mass of a finite set, squared, is at most its size times the collision
probability. This bound is attained for a uniform distribution on that set. -/
theorem output_mass_sq_le (f : Word → Word) (n : ℕ) (S : Finset Word)
    (hS : S ⊆ outputs f n) :
    (∑ y ∈ S, mass f n y) ^ 2 ≤ (S.card : ℚ) * collision f n := by
  refine (sq_sum_le_card_mul_sum_sq (s := S) (f := mass f n)).trans ?_
  rw [collision_eq]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hS (fun y _ _ => sq_nonneg (mass f n y))) (by positivity)

/-- No polynomial-sized selection of outputs can carry non-negligible mass. -/
theorem small_output_set_negligible {f : Word → Word} (hf : Secure f) (k d : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ S : Finset Word, S ⊆ outputs f n →
      S.card ≤ n ^ d → (∑ y ∈ S, mass f n y) < 1 / (n : ℚ) ^ k := by
  obtain ⟨N, hN, hs⟩ := collision_negligible hf (2 * k + d)
  refine ⟨N, hN, fun n hn S hS hcard => ?_⟩
  have hp : (0 : ℚ) < n := by exact_mod_cast hN.trans_le hn
  have hmass := output_mass_sq_le f n S hS
  have hcoll : 0 ≤ collision f n := by
    rw [collision_eq]
    exact sum_nonneg fun y _ => sq_nonneg (mass f n y)
  have hcard' : (S.card : ℚ) ≤ (n : ℚ) ^ d := by exact_mod_cast hcard
  have hbound := (hmass.trans (mul_le_mul_of_nonneg_right hcard' hcoll)).trans_lt
    (mul_lt_mul_of_pos_left (hs n hn) (pow_pos hp d))
  have heq : (n : ℚ) ^ d * (1 / (n : ℚ) ^ (2 * k + d)) = (1 / (n : ℚ) ^ k) ^ 2 := by
    rw [pow_add, mul_comm 2 k, pow_mul, div_pow, one_pow]
    field_simp
  rw [heq] at hbound
  by_contra! hbad
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1 / (n : ℚ) ^ k by positivity) hbad 2
  exact (not_lt_of_ge hpow) hbound

/-- The mass on outputs whose individual fibre mass is at least a given threshold,
multiplied by that threshold, is bounded by the collision probability. -/
theorem heavy_output_mass_le (f : Word → Word) (n : ℕ) (threshold : ℚ) :
    threshold * (∑ y ∈ (outputs f n).filter (fun y => threshold ≤ mass f n y), mass f n y) ≤
      collision f n := by
  let S := (outputs f n).filter (fun y => threshold ≤ mass f n y)
  change threshold * (∑ y ∈ S, mass f n y) ≤ collision f n
  rw [mul_sum, collision_eq]
  calc
    _ ≤ ∑ y ∈ S, mass f n y ^ 2 := by
      apply sum_le_sum
      intro y hy
      have hm : 0 ≤ mass f n y := by unfold mass; positivity
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (mem_filter.mp hy).2 hm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ => sq_nonneg _)

private def wordsOfLength (n : ℕ) : Finset Word :=
  univ.image (List.ofFn : (Fin n → Bool) → List Bool)

private theorem mem_wordsOfLength (w : Word) (n : ℕ) :
    w ∈ wordsOfLength n ↔ w.length = n := by
  constructor
  · intro hw
    obtain ⟨x, _, rfl⟩ := mem_image.mp hw
    exact List.length_ofFn
  · intro h
    subst n
    exact mem_image.mpr ⟨w.get, mem_univ _, List.ofFn_get w⟩

private theorem card_wordsOfLength (n : ℕ) : (wordsOfLength n).card = 2 ^ n := by
  rw [wordsOfLength, card_image_of_injective _ List.ofFn_injective, card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private def shortWords (L : ℕ) : Finset Word :=
  (range (L + 1)).biUnion wordsOfLength

private theorem mem_shortWords (w : Word) (L : ℕ) : w ∈ shortWords L ↔ w.length ≤ L := by
  simp only [shortWords, mem_biUnion, mem_range, mem_wordsOfLength]
  constructor
  · rintro ⟨i, hi, he⟩
    omega
  · intro hw
    exact ⟨w.length, by omega, rfl⟩

private theorem sum_powers_two (m : ℕ) :
    (∑ i ∈ range m, 2 ^ i) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ]
    have hp : 0 < (2 : ℕ) ^ m := by positivity
    omega

private theorem card_shortWords_le (L : ℕ) : (shortWords L).card ≤ 2 ^ (L + 1) - 1 := by
  calc
    _ ≤ ∑ i ∈ range (L + 1), (wordsOfLength i).card := card_biUnion_le
    _ = _ := by simp only [card_wordsOfLength, sum_powers_two]

/-- For every polynomial cutoff on the number of short bitstrings, the probability of a
short output is negligible. In particular, outputs of length at most a fixed multiple of
the logarithm of the input length have negligible mass. -/
theorem short_outputs_negligible {f : Word → Word} (hf : Secure f) (k d : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ L : ℕ, 2 ^ (L + 1) - 1 ≤ n ^ d →
      ∑ y ∈ (outputs f n).filter (fun y => y.length ≤ L), mass f n y < 1 / (n : ℚ) ^ k := by
  obtain ⟨N, hN, hs⟩ := small_output_set_negligible hf k d
  refine ⟨N, hN, fun n hn L hL => ?_⟩
  apply hs n hn _ (filter_subset _ _)
  have hsub : (outputs f n).filter (fun y => y.length ≤ L) ⊆ shortWords L := by
    intro y hy
    exact (mem_shortWords y L).mpr (mem_filter.mp hy).2
  exact (card_le_card hsub).trans ((card_shortWords_le L).trans hL)

/-- At large lengths no uniform logarithmic-sized bound on all output words is possible.
This is stated arithmetically to retain the exact count of potentially short Boolean lists. -/
theorem length_bound_excluded {f : Word → Word} (hf : Secure f) (d : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ L : ℕ, 2 ^ (L + 1) - 1 ≤ n ^ d →
      ∃ x : Fin n → Bool, L < (f (List.ofFn x)).length := by
  obtain ⟨N, hN, hs⟩ := range_superpolynomial hf d
  refine ⟨N, hN, fun n hn L hL => ?_⟩
  by_contra! hbad
  have hsub : outputs f n ⊆ shortWords L := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact (mem_shortWords _ _).mpr (hbad x)
  have h := (card_le_card hsub).trans ((card_shortWords_le L).trans hL)
  exact (not_lt_of_ge h) (hs n hn)

private theorem log_cutoff (n : ℕ) (hn : 2 ≤ n) (d : ℕ) :
    2 ^ (d * Nat.log2 n + 1) - 1 ≤ n ^ (d + 1) := by
  have hn0 : 0 < n := by omega
  have hl : 2 ^ Nat.log2 n ≤ n := (Nat.le_log2 hn0.ne').mp le_rfl
  have hp : (2 ^ Nat.log2 n) ^ d ≤ n ^ d := Nat.pow_le_pow_left hl d
  rw [pow_succ, mul_comm d (Nat.log2 n), pow_mul, pow_succ]
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hp hn)

/-- For every fixed multiplier, outputs of at most that many binary logarithms
of input length have negligible probability. -/
theorem logarithmically_short_outputs_negligible {f : Word → Word} (hf : Secure f) (k d : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (((univ.filter fun x : Fin n → Bool => (f (List.ofFn x)).length ≤ d * Nat.log2 n).card : ℚ)) /
        (2 : ℚ) ^ n < 1 / (n : ℚ) ^ k := by
  obtain ⟨N, _, hs⟩ := short_outputs_negligible hf k (d + 1)
  refine ⟨max 2 N, le_max_left _ _, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hsum := hs n ((le_max_right _ _).trans hn) _ (log_cutoff n hn2 d)
  rw [sum_mass_eq_event] at hsum
  simpa only [mem_filter, outputs, mem_image, mem_univ, true_and,
    exists_and_left, exists_apply_eq_apply, true_and] using hsum

#print axioms heavy_output_mass_le
#print axioms small_output_set_negligible
#print axioms short_outputs_negligible
#print axioms length_bound_excluded
#print axioms logarithmically_short_outputs_negligible

end PnpRandomGuess
