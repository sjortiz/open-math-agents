import GuessMachine

/-! Collision, image-size, and fibre bounds for the exact registered R4.H1 experiment. -/

namespace PnpRandomGuess

open Finset Turing ComplexityTheory

def outputs (f : Word → Word) (n : ℕ) : Finset Word :=
  univ.image (fun x : Fin n → Bool => f (List.ofFn x))

def fibre (f : Word → Word) (n : ℕ) (y : Word) : Finset (Fin n → Bool) :=
  univ.filter (fun x => f (List.ofFn x) = y)

def mass (f : Word → Word) (n : ℕ) (y : Word) : ℚ :=
  ((fibre f n y).card : ℚ) / (2 : ℚ) ^ n

def collision (f : Word → Word) (n : ℕ) : ℚ :=
  (((univ.filter fun sample : (Fin n → Bool) × (Fin n → Bool) =>
    f (List.ofFn sample.2) = f (List.ofFn sample.1)).card : ℚ)) / (2 : ℚ) ^ (n + n)

theorem collision_eq (f : Word → Word) (n : ℕ) :
    collision f n = ∑ y ∈ outputs f n, mass f n y ^ 2 := by
  classical
  let g (x : Fin n → Bool) := f (List.ofFn x)
  let C := univ.filter fun z : (Fin n → Bool) × (Fin n → Bool) => g z.2 = g z.1
  have himage (z : (Fin n → Bool) × (Fin n → Bool)) (_hz : z ∈ C) : g z.1 ∈ outputs f n := mem_image_of_mem _ (mem_univ z.1)
  have hcard := card_eq_sum_card_fiberwise (s := C) (t := outputs f n) (f := fun z => g z.1) (fun z hz => himage z hz)
  have heq (y : Word) : C.filter (fun z => g z.1 = y) = (fibre f n y) ×ˢ (fibre f n y) := by
    ext z
    simp only [C, fibre, mem_filter, mem_univ, true_and, mem_product, g]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h', h.trans h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨h'.trans h.symm, h⟩
  change (C.card : ℚ) / (2 : ℚ) ^ (n + n) = _
  rw [hcard, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro y _
  rw [heq, card_product, Nat.cast_mul, pow_add, mass, pow_two, div_mul_div_comm]

theorem sum_mass (f : Word → Word) (n : ℕ) : ∑ y ∈ outputs f n, mass f n y = 1 := by
  classical
  let g (x : Fin n → Bool) := f (List.ofFn x)
  have hcard : Fintype.card (Fin n → Bool) = ∑ y ∈ outputs f n, (fibre f n y).card :=
    card_eq_sum_card_fiberwise (f := g)
      (fun x _ => mem_image_of_mem _ (mem_univ x))
  have hp : 0 < (2 : ℚ) ^ n := by positivity
  simp only [mass, ← sum_div, ← Nat.cast_sum, ← hcard, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, div_self hp.ne']

theorem inverse_range_le_collision (f : Word → Word) (n : ℕ) :
    1 / ((outputs f n).card : ℚ) ≤ collision f n := by
  have hne : (outputs f n).Nonempty := by
    exact ⟨_, mem_image_of_mem _ (mem_univ (fun _ => false))⟩
  have hp : (0 : ℚ) < (outputs f n).card := by exact_mod_cast hne.card_pos
  apply (div_le_iff₀ hp).mpr
  have hs := sq_sum_le_card_mul_sum_sq (s := outputs f n) (f := mass f n)
  rwa [sum_mass, one_pow, ← collision_eq, mul_comm] at hs

theorem mass_sq_le_collision (f : Word → Word) (n : ℕ) (y : Word) :
    mass f n y ^ 2 ≤ collision f n := by
  classical
  rw [collision_eq]
  by_cases hy : y ∈ outputs f n
  · exact single_le_sum (fun y _ => sq_nonneg (mass f n y)) hy
  · have hzero : fibre f n y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply hy
      exact mem_image.mpr ⟨x, mem_univ _, (mem_filter.mp hx).2⟩
    rw [mass, hzero, card_empty, Nat.cast_zero, zero_div, zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun y _ => sq_nonneg (mass f n y)

/-- The security clause of the actual existential target, exposed at a fixed function. -/
def Secure (f : Word → Word) : Prop :=
  ∀ (invert : Arg → Word) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime inputCode id invert) →
    ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      (((univ.filter fun sample : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
        let y := f (List.ofFn sample.1)
        f (invert (n, y, List.ofFn sample.2)) = y).card : ℚ)) /
        (2 : ℚ) ^ (n + coins.eval n) < 1 / (n : ℚ) ^ k

theorem collision_negligible {f : Word → Word} (h : Secure f) (k : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → collision f n < 1 / (n : ℚ) ^ k := by
  obtain ⟨N, hN, hs⟩ := h guess Polynomial.X ⟨guessMachine⟩ k
  refine ⟨N, hN, fun n hn => ?_⟩
  have hh := hs n hn
  generalize heval : (Polynomial.X : Polynomial ℕ).eval n = m at hh
  have hm : m = n := heval.symm.trans (Polynomial.eval_X)
  clear heval
  subst m
  exact hh

theorem range_superpolynomial {f : Word → Word} (h : Secure f) (k : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → n ^ k < (outputs f n).card := by
  obtain ⟨N, hN, hh⟩ := collision_negligible h k
  refine ⟨N, hN, fun n hn => ?_⟩
  have hpos : (0 : ℚ) < (n : ℚ) ^ k := by
    have hp : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hN.trans_le hn
    positivity
  have hcmp := (inverse_range_le_collision f n).trans_lt (hh n hn)
  have hz : (0 : ℚ) < (outputs f n).card := by
    exact_mod_cast (show (outputs f n).Nonempty from
      ⟨_, mem_image_of_mem _ (mem_univ (fun _ => false))⟩).card_pos
  have hs : (n : ℚ) ^ k < (outputs f n).card := by
    by_contra! hle
    have hrev := one_div_le_one_div_of_le hz hle
    exact (not_lt_of_ge hrev) hcmp
  exact_mod_cast hs

theorem fibres_negligible {f : Word → Word} (h : Secure f) (k : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ y : Word, mass f n y < 1 / (n : ℚ) ^ k := by
  obtain ⟨N, hN, hh⟩ := collision_negligible h (2 * k)
  refine ⟨N, hN, fun n hn y => ?_⟩
  have hpos : (0 : ℚ) < (n : ℚ) ^ k := by
    have hp : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hN.trans_le hn
    positivity
  have hcmp := (mass_sq_le_collision f n y).trans_lt (hh n hn)
  rw [mul_comm 2 k, pow_mul, ← one_pow 2, ← div_pow] at hcmp
  by_contra! hle
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1 / (n : ℚ) ^ k by positivity) hle 2
  exact (not_lt_of_ge hpow) hcmp

/-- Every witness to the catalogue target has superpolynomial image size and negligible fibres. -/
theorem registered_witness_bounds (h : OMA.R_ComplexityTheory_P_ne_NP_R4.H1) :
    ∃ f : Word → Word, Nonempty (TM2ComputableInPolyTime id id f) ∧ Secure f ∧
      (∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → collision f n < 1 / (n : ℚ) ^ k) ∧
      (∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → n ^ k < (outputs f n).card) ∧
      (∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ y : Word,
         mass f n y < 1 / (n : ℚ) ^ k) := by
  obtain ⟨f, hf, hsec⟩ := h
  exact ⟨f, hf, hsec, collision_negligible hsec, range_superpolynomial hsec,
    fibres_negligible hsec⟩

#print axioms registered_witness_bounds

end PnpRandomGuess
