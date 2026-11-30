import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic

namespace Erdos470Research

set_option maxRecDepth 2048 in
private theorem prime313 : Nat.Prime 313 := by decide

private theorem sumDivisors315 : ∑ d ∈ (315 : ℕ).divisors, d = 624 := by decide

private theorem sumProperDivisors315 : ∑ d ∈ (315 : ℕ).properDivisors, d = 309 := by
  have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 315)
  rw [sumDivisors315] at h
  omega

private theorem sumDivisors98595 : ∑ d ∈ (98595 : ℕ).divisors, d = 195936 := by
  have hc : Nat.Coprime 315 313 := by decide
  have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
  simp only [ArithmeticFunction.sigma_one_apply] at h
  have hp : ∑ d ∈ (313 : ℕ).divisors, d = 314 := by decide
  rw [sumDivisors315, hp] at h
  exact h

private theorem dvd315_or_eq313 {d : ℕ} (hd : d ∣ 98595) (hle : d ≤ 630) :
    d ∣ 315 ∨ d = 313 := by
  by_cases h : 313 ∣ d
  · obtain ⟨k, hk⟩ := h
    have hkpos : 0 < k := by
      have hdpos := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 98595)
      omega
    have h2 : k ≠ 2 := by
      intro h2
      have h626 : ¬ (626 : ℕ) ∣ 98595 := by decide
      apply h626
      rwa [hk, h2] at hd
    right
    omega
  · left
    exact ((prime313.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right
      (show d ∣ 315 * 313 from hd))

private theorem sumSubsetDivisors315_ne_two (s : Finset ℕ)
    (hsub : s ⊆ (315 : ℕ).divisors) : ∑ d ∈ s, d ≠ 2 := by
  intro hsum
  have hs : s ⊆ {1} := by
    intro d hd
    have hle : d ≤ ∑ d ∈ s, d :=
      Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    have hp := Nat.pos_of_mem_divisors (hsub hd)
    have hnd : d ≠ 2 := by
      intro h
      have htwo : ¬ 2 ∣ 315 := by decide
      exact htwo (h ▸ Nat.dvd_of_mem_divisors (hsub hd))
    have hd1 : d = 1 := by omega
    simp [hd1]
  have hbound : ∑ d ∈ s, d ≤ ∑ d ∈ ({1} : Finset ℕ), d :=
    Finset.sum_le_sum_of_subset hs
  simp [hsum] at hbound

theorem gap98595 (s : Finset ℕ) (hsub : s ⊆ (98595 : ℕ).divisors) :
    ∑ d ∈ s, d ≠ 630 := by
  intro hsum
  have hd : ∀ d ∈ s, d ∈ (315 : ℕ).divisors ∨ d = 313 := by
    intro d hds
    have hdle : d ≤ ∑ d ∈ s, d :=
      Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hds
    rcases dvd315_or_eq313 (Nat.dvd_of_mem_divisors (hsub hds)) (hsum ▸ hdle) with
      hdvd | heq
    · left
      exact Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
    · exact Or.inr heq
  let t := s.erase 313
  have ht : t ⊆ (315 : ℕ).divisors := by
    intro d hdt
    have he := Finset.mem_erase.mp hdt
    exact (hd d he.2).resolve_right he.1
  by_cases h313 : 313 ∈ s
  · have htSum : ∑ d ∈ t, d = 317 := by
      have he := Finset.sum_erase_add s id h313
      change (∑ d ∈ t, d) + 313 = ∑ d ∈ s, d at he
      omega
    by_cases h315 : 315 ∈ t
    · have htwo := sumSubsetDivisors315_ne_two (t.erase 315)
          (Finset.erase_subset _ _ |>.trans ht)
      have he := Finset.sum_erase_add t id h315
      change (∑ d ∈ t.erase 315, d) + 315 = ∑ d ∈ t, d at he
      omega
    · have hproper : t ⊆ (315 : ℕ).properDivisors := by
        intro d hdt
        have hv := ht hdt
        exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors hv,
          lt_of_le_of_ne (Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_divisors hv))
            (fun he => h315 (he ▸ hdt))⟩
      have hle : ∑ d ∈ t, d ≤ ∑ d ∈ (315 : ℕ).properDivisors, d :=
        Finset.sum_le_sum_of_subset hproper
      rw [sumProperDivisors315] at hle
      omega
  · have he : t = s := Finset.erase_eq_of_notMem h313
    have hle : ∑ d ∈ t, d ≤ ∑ d ∈ (315 : ℕ).divisors, d :=
      Finset.sum_le_sum_of_subset ht
    rw [he, hsum, sumDivisors315] at hle
    omega


theorem weird_of_multiplier_98595 (t : ℕ)
    (hE : 32656 * (∑ d ∈ t.divisors, d) = 32865 * t + 105)
    (hprime : ∀ p ∈ t.primeFactors, 630 < p) :
    (98595 * t).Weird ∧ Odd (98595 * t) := by
  have ht : 0 < t := by
    by_contra! h
    have ht : t = 0 := by omega
    simp [ht] at hE
  have hodd : Odd t := by
    rw [Nat.odd_iff]
    by_contra! h
    have htwo : 2 ∣ t := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h := hprime 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, ht.ne'⟩)
    omega
  have hcop : Nat.Coprime 98595 t := by
    apply Nat.coprime_of_dvd
    intro p hpp hpm hpt
    have hp := hprime p (Nat.mem_primeFactors.mpr ⟨hpp, hpt, ht.ne'⟩)
    rcases hpp.dvd_mul.mp (show p ∣ 315 * 313 from hpm) with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 315) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 313) h
      omega
  have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  simp only [ArithmeticFunction.sigma_one_apply] at h
  rw [sumDivisors98595, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  refine ⟨⟨?_, ?_⟩, (by decide : Odd (98595 : ℕ)).mul hodd⟩
  · show 98595 * t < ∑ d ∈ (98595 * t).properDivisors, d
    omega
  · rintro ⟨_, S, hsub, hs⟩
    have hdifference := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
    have hsum : ∑ d ∈ (98595 * t).properDivisors \ S, d = 630 := by omega
    apply gap98595 _ _ hsum
    intro d hd
    have hdvd := (Nat.mem_properDivisors.mp (Finset.mem_sdiff.mp hd).1).1
    refine Nat.mem_divisors.mpr ⟨?_, by decide⟩
    have hdt : Nat.Coprime d t := by
      apply Nat.coprime_of_dvd
      intro p hpp hpd hpt
      have hp := hprime p (Nat.mem_primeFactors.mpr ⟨hpp, hpt, ht.ne'⟩)
      have hdpos := Nat.pos_of_dvd_of_pos hdvd (Nat.mul_pos (by decide) ht)
      have hp_le := Nat.le_of_dvd hdpos hpd
      have hd_le := Finset.single_le_sum (f := fun d : ℕ => d)
        (fun _ _ => Nat.zero_le _) hd
      omega
    exact hdt.dvd_of_dvd_mul_right hdvd


theorem congruences_of_multiplier_98595 (t : ℕ)
    (hE : 32656 * (∑ d ∈ t.divisors, d) = 32865 * t + 105) :
    t % 32656 = 32343 ∧ (∑ d ∈ t.divisors, d) % 32865 = 32550 := by
  have h1 : 32656 ∣ t + 313 := by
    have hscaled : 625 * (32656 * (∑ d ∈ t.divisors, d)) =
        625 * (32865 * t + 105) := congrArg (625 * ·) hE
    omega
  have h2 : (∑ d ∈ t.divisors, d) % 32865 = 32550 := by
    have hscaled : 32236 * (32656 * (∑ d ∈ t.divisors, d)) =
        32236 * (32865 * t + 105) := congrArg (32236 * ·) hE
    omega
  refine ⟨?_, h2⟩
  omega

end Erdos470Research

#print axioms Erdos470Research.gap98595
#print axioms Erdos470Research.weird_of_multiplier_98595

#print axioms Erdos470Research.congruences_of_multiplier_98595
