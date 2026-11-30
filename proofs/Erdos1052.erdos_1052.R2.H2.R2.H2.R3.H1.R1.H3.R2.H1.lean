import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R1.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R1.H3.R2
-- Credit: @sjortiz
-- H1 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1
--
-- Proof. p is odd, so p ^ e = 1 mod 4 when e is even or p = 1 mod 4; then 1 + p ^ e = 2 mod 4 has 2-adic valuation exactly 1.

theorem OMAaux.pow_mod_four_one {p e : ℕ} (hp : p % 4 = 1) : p ^ e % 4 = 1 := by
  rw [Nat.pow_mod, hp]
  norm_num

theorem OMAaux.pow_mod_four_even {p e : ℕ} (hp : p % 2 = 1) (he : Even e) : p ^ e % 4 = 1 := by
  obtain ⟨k, rfl⟩ := he
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h4 with h | h
  · exact OMAaux.pow_mod_four_one h
  · rw [Nat.pow_mod, h, ← two_mul, pow_mul, Nat.pow_mod]
    norm_num

theorem OMAaux.factorization_two_of_mod_four {m : ℕ} (hm : m % 4 = 2) : m.factorization 2 = 1 := by
  have hm0 : m ≠ 0 := by omega
  have h1 : 1 ≤ m.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mp (by rw [pow_one]; omega)
  have h2 : ¬ 2 ≤ m.factorization 2 := by
    intro h
    have h4 := (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mpr h
    norm_num at h4
    omega
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1_H3_R2.H1 := by
  intro p e pp hp2 h
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (pp.odd_of_ne_two hp2)
  have hmod : p ^ e % 4 = 1 := by
    rcases h with h | h
    · exact OMAaux.pow_mod_four_even hodd h
    · exact OMAaux.pow_mod_four_one h
  exact OMAaux.factorization_two_of_mod_four (by omega)
