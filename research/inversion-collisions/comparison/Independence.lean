import Collision
import Predictors

/-! The random-guess collision test cannot by itself imply security in this model. -/

open Finset Filter Turing

private theorem pow_eventually_lt_two_pow (k : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → n ^ k < 2 ^ n := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k (r := 2) (by norm_num)
  have hbound := h.bound (show 0 < (1 / 2 : ℝ) by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  refine ⟨max N 1, Nat.zero_lt_one.trans_le (le_max_right _ _), fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hb := hN n hnN
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hnonneg : (0 : ℝ) ≤ n := by positivity
  change ‖(n : ℝ) ^ k‖ ≤ (1 / 2 : ℝ) * ‖(2 : ℝ) ^ n‖ at hb
  rw [Real.norm_of_nonneg (pow_nonneg hnonneg _), Real.norm_of_nonneg hpos.le] at hb
  have hlt : (n : ℝ) ^ k < (2 : ℝ) ^ n := by linarith
  exact_mod_cast hlt

private theorem collision_id (n : ℕ) :
    PnpRandomGuess.collision (id : List Bool → List Bool) n = 1 / (2 : ℚ) ^ n := by
  classical
  have h : (univ.filter fun sample : (Fin n → Bool) × (Fin n → Bool) =>
      (id : List Bool → List Bool) (List.ofFn sample.2) = id (List.ofFn sample.1)) =
      univ.image (fun x : Fin n → Bool => (x, x)) := by
    ext z
    simp only [mem_filter, mem_image, mem_univ, true_and, id_eq]
    constructor
    · intro he
      exact ⟨z.1, Prod.ext rfl (List.ofFn_injective he).symm⟩
    · rintro ⟨x, rfl⟩
      rfl
  rw [PnpRandomGuess.collision, h, card_image_of_injective _ (fun _ _ he =>
    congrArg Prod.fst he), card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, pow_add]
  have hp : (2 : ℚ) ^ n ≠ 0 := by positivity
  field_simp

/-- There is a raw-polynomial function that passes the independent-random-guess
collision test at every inverse-polynomial threshold but fails H1 security. -/
theorem collision_test_strictly_weaker :
    ∃ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) ∧
      (∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        PnpRandomGuess.collision f n < 1 / (n : ℚ) ^ k) ∧
      ¬ PnpPredictor.Secure f := by
  refine ⟨id, ⟨idComputableInPolyTime id⟩, ?_, PnpPredictor.idempotent_not_secure (fun _ => rfl)⟩
  intro k
  obtain ⟨N, hN, hs⟩ := pow_eventually_lt_two_pow k
  refine ⟨N, hN, fun n hn => ?_⟩
  rw [collision_id]
  have h : (n : ℚ) ^ k < (2 : ℚ) ^ n := by exact_mod_cast hs n hn
  have hn' : (0 : ℚ) < n := by exact_mod_cast hN.trans_le hn
  exact one_div_lt_one_div_of_lt (pow_pos hn' _) h

#print axioms collision_test_strictly_weaker
