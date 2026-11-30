import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

open Finset

namespace Erdos470Research

theorem sigma_mul_step {u v : ℕ} (hu : 0 < u) (hv : 1 < v) :
    v * (∑ d ∈ u.divisors, d) + 1 ≤ ∑ d ∈ (u * v).divisors, d := by
  let scale : ℕ ↪ ℕ :=
    ⟨fun d => d * v, fun x y h => Nat.eq_of_mul_eq_mul_right (by omega) h⟩
  have hproduct : u * v ≠ 0 := Nat.mul_ne_zero hu.ne' (by omega)
  have hsub : insert 1 (u.divisors.map scale) ⊆ (u * v).divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.one_mem_divisors.mpr hproduct
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
      exact Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors ha) v, hproduct⟩
  have hone : 1 ∉ u.divisors.map scale := by
    intro h
    obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp h
    change a * v = 1 at heq
    have hle : v ≤ a * v := Nat.le_mul_of_pos_left _ (Nat.pos_of_mem_divisors ha)
    omega
  calc
    _ = ∑ d ∈ insert 1 (u.divisors.map scale), d := by
      rw [Finset.sum_insert hone, Finset.sum_map, Finset.mul_sum]
      simp [scale, Nat.mul_comm, Nat.add_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

theorem weighted_excess_proper_divisor {c d n e : ℕ} (hn : 0 < n)
    (hexcess : c * (∑ i ∈ n.divisors, i) = d * n + e) (he : e < c) :
    ∀ u ∈ n.properDivisors, c * (∑ i ∈ u.divisors, i) < d * u := by
  intro u hu
  obtain ⟨hudvd, hult⟩ := Nat.mem_properDivisors.mp hu
  obtain ⟨v, hv⟩ := hudvd
  have hup : 0 < u := Nat.pos_of_dvd_of_pos (by exact ⟨v, hv⟩) hn
  have hvp : 1 < v := by
    by_contra! h
    interval_cases v <;> simp_all
  by_contra! hlarge
  have hbound := Nat.mul_le_mul_left c (sigma_mul_step hup hvp)
  rw [← hv, hexcess] at hbound
  have hscaled := Nat.mul_le_mul_right v hlarge
  simp only [Nat.mul_add, Nat.mul_one] at hbound
  have hring : c * (v * (∑ i ∈ u.divisors, i)) =
      (c * (∑ i ∈ u.divisors, i)) * v := by ring
  have hnring : d * n = d * u * v := by rw [hv, mul_assoc]
  omega

end Erdos470Research
