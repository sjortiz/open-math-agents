import Conflicts

/-!
# Two infinite exclusions for the powerful core `5^4`

The fixed core forces the prime path `313 → 157 → 79` through the
successors. Two seed congruences would overfill the available valuation.
-/

namespace UnitaryResidual.Core625

open scoped BigOperators

theorem numerator {a : ℕ} (ha : 0 < a) :
    unitaryNumerator (2 ^ a * 625) = (2 ^ a + 1) * 626 := by
  have h5 : Nat.Prime 5 := by decide
  have h625 : (625 : ℕ) = 5 ^ 4 := by decide
  have hs : (2 ^ a * 625).primeFactors = {2, 5} := by
    rw [h625, Nat.primeFactors_mul (by positivity) (by decide),
      Nat.primeFactors_pow _ ha.ne', Nat.primeFactors_pow _ (by decide),
      Nat.prime_two.primeFactors, h5.primeFactors]
    rfl
  have hfact : (2 ^ a * 625).factorization = Finsupp.single 2 a + Finsupp.single 5 4 := by
    rw [h625, Nat.factorization_mul (by positivity) (by decide),
      Nat.prime_two.factorization_pow, h5.factorization_pow]
  unfold unitaryNumerator
  rw [hs, Finset.prod_insert (by decide), Finset.prod_singleton, hfact]
  norm_num [Finsupp.add_apply, Finsupp.single_apply, Nat.add_comm]

theorem terminal_five (a : ℕ) : (2 * (2 ^ a * 625)).factorization 5 = 4 := by
  have he : 2 * (2 ^ a * 625) = 2 ^ (a + 1) * 5 ^ 4 := by
    rw [show (625 : ℕ) = 5 ^ 4 by decide, pow_succ' 2 a]
    ac_rfl
  rw [he, Nat.factorization_mul (by positivity) (by decide),
    Nat.prime_two.factorization_pow, (by decide : Nat.Prime 5).factorization_pow]
  norm_num [Finsupp.add_apply, Finsupp.single_apply]

theorem outside_terminal {a p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hc : ¬ p ∣ 625) :
    ¬ p ∣ 2 * (2 ^ a * 625) := by
  intro hd
  have hn : ¬ p ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  rcases (hp.dvd_mul.mp hd).resolve_left hn |> hp.dvd_mul.mp with h | h
  · exact hn (hp.dvd_of_dvd_pow h)
  · exact hc h

theorem force313 (a : ℕ) : Forced ((2 ^ a + 1) * 626) (2 * (2 ^ a * 625)) 313 :=
  .seed (by norm_num) (outside_terminal (by norm_num) (by decide) (by decide))
    (dvd_mul_of_dvd_right (by decide : 313 ∣ 626) _)

theorem force157 (a : ℕ) : Forced ((2 ^ a + 1) * 626) (2 * (2 ^ a * 625)) 157 :=
  .next (force313 a) (by decide) (outside_terminal (by decide) (by decide) (by decide))
    (by decide)

theorem force79 (a : ℕ) : Forced ((2 ^ a + 1) * 626) (2 * (2 ^ a * 625)) 79 :=
  .next (force157 a) (by decide) (outside_terminal (by decide) (by decide) (by decide))
    (by decide)

theorem test_of_residue_26_mod52 {a : ℕ} (ha : a % 52 = 26) :
    ¬ registeredTest a 625 := by
  rintro ⟨h5, S, _, hI, hP, hB⟩
  rw [numerator (by omega)] at hB
  have hsol : Solution ((2 ^ a + 1) * 626) (2 * (2 ^ a * 625)) S :=
    ⟨fun p hp => ⟨(hP p hp).1, by have := (Finset.mem_Icc.mp (hI hp)).1; omega⟩, hB⟩
  have hseed : 157 ∣ 2 ^ a + 1 :=
    seed_factor_of_residue (by decide +kernel) (by decide +kernel) ha
  exact no_solution_of_duplicate (by positivity) (by positivity) (by decide : Nat.Prime 157)
    (outside_terminal (by decide) (by decide) (by decide))
    (dvd_mul_of_dvd_left hseed _) (force313 a) (by decide) ⟨S, hsol⟩

theorem test_of_residue_250_mod500 {a : ℕ} (ha : a % 500 = 250) :
    ¬ registeredTest a 625 := by
  rintro ⟨h5, S, _, hI, hP, hB⟩
  rw [numerator (by omega)] at hB
  have hu : 0 < (2 ^ a + 1) * 626 := by positivity
  have hsol : Solution ((2 ^ a + 1) * 626) (2 * (2 ^ a * 625)) S :=
    ⟨fun p hp => ⟨(hP p hp).1, by have := (Finset.mem_Icc.mp (hI hp)).1; omega⟩, hB⟩
  have hn : 5 ∉ S := fun hm => (hP 5 hm).2
    (dvd_mul_of_dvd_right (by decide : 5 ∣ 625) _)
  have hseed : 625 ∣ 2 ^ a + 1 :=
    seed_factor_of_residue (by decide +kernel) (by decide +kernel) ha
  have hsat : (2 * (2 ^ a * 625)).factorization 5 ≤ ((2 ^ a + 1) * 626).factorization 5 := by
    rw [terminal_five, ← (by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hu.ne']
    exact dvd_mul_of_dvd_left hseed _
  exact contradiction_of_reserved_slot hu (by positivity) (by decide) hsol hn
    (force79 a) (by decide) hsat

theorem passes_false_of_residue {a : ℕ} (ha : a % 52 = 26 ∨ a % 500 = 250) :
    passes a 625 = false := by
  cases he : passes a 625 with
  | false => rfl
  | true =>
    have h := (passes_iff (by decide : 0 < 625)).mp he
    exact (ha.elim (fun hm => test_of_residue_26_mod52 hm h)
      (fun hm => test_of_residue_250_mod500 hm h)).elim

#print axioms test_of_residue_26_mod52
#print axioms test_of_residue_250_mod500
#print axioms passes_false_of_residue

end UnitaryResidual.Core625
