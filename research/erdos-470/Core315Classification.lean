import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic

open Finset

namespace Erdos470Core315

private theorem propagate {d n : ℕ} (hn : 0 < n) (hdn : d ∣ n) (hd : d.Pseudoperfect) :
    n.Pseudoperfect := by
  obtain ⟨k, rfl⟩ := hdn
  obtain ⟨_, s, hs, hsum⟩ := hd
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  refine ⟨hn, s.image (fun i => i * k), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Nat.mem_properDivisors.mp (hs hi)
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hi'.1 k, Nat.mul_lt_mul_of_lt_of_le hi'.2 le_rfl hk⟩
  · rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hk h), ← Finset.sum_mul, hsum]

private theorem coreSuspects {n t : ℕ} (hn : 0 < n) (hw : n.Weird) (heq : n = 315 * t) :
    Nat.Coprime 315 t := by
  apply Nat.coprime_of_dvd
  intro p hp hcore ht
  have h312 : p = 3 ∨ p = 5 ∨ p = 7 := by
    have hh : p ∣ 3 ^ 2 * 5 * 7 := hcore
    rcases hp.dvd_mul.mp hh with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
      · exact Or.inr <| Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h)
    · exact Or.inr <| Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).mp h)
  have hmult : (315 * p) ∣ n := heq ▸ Nat.mul_dvd_mul_left 315 ht
  apply hw.2
  refine propagate hn hmult ?_
  rcases h312 with hp' | hp' | hp'
  · subst p
    exact ⟨by decide, ({1,9,21,27,35,45,63,105,135,189,315} : Finset ℕ), by decide, by decide⟩
  · subst p
    exact ⟨by decide, ({3,9,35,45,63,75,105,175,225,315,525} : Finset ℕ), by decide, by decide⟩
  · subst p
    exact ⟨by decide, ({1,3,21,35,45,49,63,105,147,245,315,441,735} : Finset ℕ), by decide, by decide⟩

private def bits : List ℕ → ℕ
  | [] => 1
  | x :: xs => bits xs ||| (bits xs <<< x)

private theorem subsetBits {xs : List ℕ} (hxs : xs.Nodup) (n : ℕ) :
    (bits xs).testBit n = true ↔ ∃ s ⊆ xs.toFinset, ∑ d ∈ s, d = n := by
  induction xs generalizing n with
  | nil =>
    rw [bits, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl
      exact ⟨∅, Finset.empty_subset _, by simp⟩
    · rintro ⟨s, hs, hsum⟩
      have h : s = ∅ := Finset.subset_empty.mp (by simpa using hs)
      subst s
      simpa using hsum.symm
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hxs
    rw [bits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true_iff,
      Bool.and_eq_true_iff, decide_eq_true_eq, ih hxs, ih hxs]
    constructor
    · rintro (⟨s, hs, hsum⟩ | ⟨hle, s, hs, hsum⟩)
      · exact ⟨s, hs.trans (by simp), hsum⟩
      · have hxn : x ∉ s := fun h => hx (List.mem_toFinset.mp (hs h))
        refine ⟨insert x s, ?_, ?_⟩
        · simpa using insert_subset_insert x hs
        · rw [Finset.sum_insert hxn, hsum]
          omega
    · rintro ⟨s, hs, hsum⟩
      by_cases h : x ∈ s
      · right
        have hsub : s.erase x ⊆ xs.toFinset := by
          intro d hd
          have hh := Finset.mem_erase.mp hd
          have hmem := hs hh.2
          simpa [hh.1] using hmem
        have hst := Finset.sum_erase_add s (fun d : ℕ => d) h
        exact ⟨by omega, s.erase x, hsub, by omega⟩
      · left
        refine ⟨s, ?_, hsum⟩
        intro d hd
        have hne : d ≠ x := fun he => h (he ▸ hd)
        have hmem := hs hd
        simpa [hne] using hmem

private def divisors315 : List ℕ := [1,3,5,7,9,15,21,35,45,63,105,315]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem bitsExceptions :
    ∀ p ∈ Finset.Icc 11 630, p.Prime → p ≠ 313 → p ≠ 317 →
      (bits divisors315).testBit (630 - p) = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem bitsSmall :
    ∀ p ∈ Finset.range 52, (bits divisors315).testBit (6 + 12 * p) = true := by decide

private theorem bitsNo630 : (bits divisors315).testBit 630 = false ∧
    (bits (313 :: divisors315)).testBit 630 = false ∧
    (bits (317 :: divisors315)).testBit 630 = false := by decide

private theorem divisorsEq315 : divisors315.toFinset = (315 : ℕ).divisors := by decide

private theorem smallTargets (k : ℕ) (hk : k < 52) :
    ∃ s ⊆ (315 : ℕ).divisors, (∑ d ∈ s, d) = 6 + 12 * k := by
  rw [← divisorsEq315]
  exact (subsetBits (by decide) _).mp (bitsSmall k (Finset.mem_range.mpr hk))

theorem weird_multiple_excess {n : ℕ} (hw : n.Weird) (ho : Odd n) (hd : 315 ∣ n) :
    2 * n + 630 ≤ ∑ d ∈ n.divisors, d := by
  have hn : 0 < n := by
    obtain ⟨_, h⟩ := ho
    omega
  obtain ⟨t, ht⟩ := hd
  have hc := coreSuspects hn hw ht
  have htodd : Odd t := by
    have h := Nat.odd_mul.mp (ht ▸ ho)
    exact h.2
  have hσ : ∑ d ∈ n.divisors, d = 624 * ∑ d ∈ t.divisors, d := by
    have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
    simp only [ArithmeticFunction.sigma_one_apply] at h
    rw [show (∑ d ∈ (315 : ℕ).divisors, d) = 624 by decide] at h
    exact ht.symm ▸ h
  have hσp := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  have hab : n < ∑ d ∈ n.properDivisors, d := hw.1
  have hne : n ≠ 315 := by
    intro h
    exact (by decide : ¬ (315 : ℕ).Abundant) (h ▸ hw.1)
  have h315lt : 315 < n := by
    have h := Nat.le_of_dvd hn (show 315 ∣ n from ⟨t, ht⟩)
    omega
  by_contra! hsmall
  let E := (∑ d ∈ n.properDivisors, d) - n
  obtain ⟨u, hu⟩ := htodd
  have hEk : ∃ k : ℕ, k < 52 ∧ E = 6 + 12 * k := by
    use E / 12
    dsimp [E]
    omega
  obtain ⟨k, hk, hE⟩ := hEk
  obtain ⟨s, hsub, hsum⟩ := smallTargets k hk
  have hsProper : s ⊆ n.properDivisors := by
    intro d hd
    have hv := Nat.dvd_of_mem_divisors (hsub hd)
    apply Nat.mem_properDivisors.mpr
    exact ⟨hv.trans ⟨t,ht⟩, (Nat.le_of_dvd (by decide) hv).trans_lt h315lt⟩
  apply hw.2
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hsProper
  dsimp [E] at hE
  omega

private theorem divisorSubset {n : ℕ} (hd : 315 ∣ n) (hlt : 315 < n) :
    (315 : ℕ).divisors ⊆ n.properDivisors := by
  intro i hi
  have hid := Nat.dvd_of_mem_divisors hi
  exact Nat.mem_properDivisors.mpr
    ⟨hid.trans hd, (Nat.le_of_dvd (by decide) hid).trans_lt hlt⟩

private theorem not_pseudoperfect_forbids_excess {n : ℕ}
    (hn : 0 < n) (hnpp : ¬ n.Pseudoperfect) (hex : (∑ d ∈ n.divisors, d) = 2*n + 630)
    (s : Finset ℕ) (hs : s ⊆ n.properDivisors) :
    ∑ d ∈ s, d ≠ 630 := by
  intro hsum
  apply hnpp
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hs
  have htotal := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  omega

private theorem smallDivisorCases {t d : ℕ} (ht : 0 < t) (htodd : Odd t)
    (hallow : ∀ p ∈ t.primeFactors, 630 < p ∨ p = 313 ∨ p = 317)
    (hdvd : d ∣ 315*t) (hle : d ≤ 630) :
    d ∣ 315 ∨ (d = 313 ∧ 313 ∣ t) ∨ (d = 317 ∧ 317 ∣ t) := by
  have hdpos := Nat.pos_of_dvd_of_pos hdvd (Nat.mul_pos (by decide) ht)
  have hdodd : Odd d := by
    have hodd := (by decide : Odd (315 : ℕ)).mul htodd
    obtain ⟨r, hr⟩ := hdvd
    exact (Nat.odd_mul.mp (hr ▸ hodd)).1
  rw [Nat.odd_iff] at hdodd
  by_cases h313 : 313 ∣ d ∧ 313 ∣ t
  · right
    left
    refine ⟨?_, h313.2⟩
    obtain ⟨r, hr⟩ := h313.1
    omega
  by_cases h317 : 317 ∣ d ∧ 317 ∣ t
  · right
    right
    refine ⟨?_, h317.2⟩
    obtain ⟨r, hr⟩ := h317.1
    omega
  left
  have hcop : Nat.Coprime d t := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpt
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpt, ht.ne'⟩
    rcases hallow p hmem with h | rfl | rfl
    · exact (not_lt_of_ge ((Nat.le_of_dvd hdpos hpd).trans hle)) h
    · exact h313 ⟨hpd,hpt⟩
    · exact h317 ⟨hpd,hpt⟩
  exact hcop.dvd_of_dvd_mul_right hdvd

set_option maxRecDepth 2048 in
theorem classify_excess630 {t : ℕ} (htodd : Odd t)
    (hex : (∑ d ∈ (315*t).divisors, d) = 2*(315*t) + 630) :
    (315*t).Weird ↔
      Nat.Coprime 315 t ∧
      (∀ p ∈ t.primeFactors, 630 < p ∨ p = 313 ∨ p = 317) ∧
      ¬ (313 ∣ t ∧ 317 ∣ t) := by
  have ht : 0 < t := by
    obtain ⟨u, hu⟩ := htodd
    omega
  have hn : 0 < 315*t := Nat.mul_pos (by decide) ht
  have hn315 : 315 < 315*t := by
    by_contra! h
    have ht1 : t = 1 := by omega
    rw [ht1, Nat.mul_one, show (∑ d ∈ (315 : ℕ).divisors, d) = 624 by decide] at hex
    omega
  have hsub := divisorSubset (dvd_mul_right 315 t) hn315
  have hprimeProper {p : ℕ} (hp : p ∣ t) : p ∈ (315*t).properDivisors := by
    exact Nat.mem_properDivisors.mpr ⟨hp.trans (dvd_mul_left t 315), by
      have h := Nat.le_of_dvd ht hp
      omega⟩
  constructor
  · intro hw
    have hcop := coreSuspects hn hw rfl
    refine ⟨hcop, ?_, ?_⟩
    · intro p hp
      by_cases hbig : 630 < p
      · exact Or.inl hbig
      by_cases h313 : p = 313
      · exact Or.inr (Or.inl h313)
      by_cases h317 : p = 317
      · exact Or.inr (Or.inr h317)
      exfalso
      obtain ⟨hpp,hpt,_⟩ := Nat.mem_primeFactors.mp hp
      have hnp : ¬ p ∣ 315 := by
        intro h
        have hc := hcop.coprime_dvd_left h
        exact (hpp.coprime_iff_not_dvd.mp (hc.coprime_dvd_right hpt)) (dvd_refl p)
      have h2 : p ≠ 2 := by
        rintro rfl
        rw [Nat.odd_iff] at htodd
        have := Nat.dvd_iff_mod_eq_zero.mp hpt
        omega
      have h11 : 11 ≤ p := by
        by_contra! h
        interval_cases p <;> (try norm_num at hpp) <;> (try norm_num at hnp) <;> (try norm_num at h2)
      have hbits := bitsExceptions p (Finset.mem_Icc.mpr ⟨h11, by omega⟩) hpp h313 h317
      obtain ⟨s, hs, hsum⟩ := (subsetBits (by decide) _).mp hbits
      rw [divisorsEq315] at hs
      have hpnot : p ∉ s := fun h => hnp (Nat.dvd_of_mem_divisors (hs h))
      have hproper : insert p s ⊆ (315*t).properDivisors :=
        insert_subset (hprimeProper hpt) (hs.trans hsub)
      apply not_pseudoperfect_forbids_excess hn hw.2 hex _ hproper
      rw [Finset.sum_insert hpnot, hsum]
      omega
    · rintro ⟨h313,h317⟩
      have hs : ({313,317} : Finset ℕ) ⊆ (315*t).properDivisors := by
        exact insert_subset (hprimeProper h313) (singleton_subset_iff.2 (hprimeProper h317))
      exact not_pseudoperfect_forbids_excess hn hw.2 hex _ hs (by decide)
  · rintro ⟨_, hallow, hboth⟩
    have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 315*t)
    refine ⟨?_, ?_⟩
    · show 315*t < ∑ d ∈ (315*t).properDivisors, d
      omega
    · rintro ⟨_, s, hs, hsum⟩
      have he : ∑ d ∈ (315*t).properDivisors \ s, d = 630 := by
        have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hs
        omega
      let S := (315*t).properDivisors \ s
      have hcases : ∀ d ∈ S, d ∣ 315 ∨ (d = 313 ∧ 313 ∣ t) ∨ (d = 317 ∧ 317 ∣ t) := by
        intro d hd
        have hdvd := (Nat.mem_properDivisors.mp (Finset.mem_sdiff.mp hd).1).1
        have hle := Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hd
        exact smallDivisorCases ht htodd hallow hdvd (he ▸ hle)
      by_cases h313 : 313 ∣ t
      · have h317 : ¬ 317 ∣ t := fun h => hboth ⟨h313,h⟩
        have hS : S ⊆ (313 :: divisors315).toFinset := by
          intro d hd
          rcases hcases d hd with h | ⟨rfl,_⟩ | ⟨_,htd⟩
          · simp only [List.toFinset_cons, Finset.mem_insert]
            exact Or.inr (divisorsEq315 ▸ Nat.mem_divisors.mpr ⟨h, by decide⟩)
          · simp
          · exact (h317 htd).elim
        have hb := (subsetBits (by decide) 630).mpr ⟨S,hS,he⟩
        rw [bitsNo630.2.1] at hb
        contradiction
      · have hS : S ⊆ (317 :: divisors315).toFinset := by
          intro d hd
          rcases hcases d hd with h | ⟨_,htd⟩ | ⟨rfl,_⟩
          · simp only [List.toFinset_cons, Finset.mem_insert]
            exact Or.inr (divisorsEq315 ▸ Nat.mem_divisors.mpr ⟨h, by decide⟩)
          · exact (h313 htd).elim
          · simp
        have hb := (subsetBits (by decide) 630).mpr ⟨S,hS,he⟩
        rw [bitsNo630.2.2] at hb
        contradiction

end Erdos470Core315

#print axioms Erdos470Core315.weird_multiple_excess
#print axioms Erdos470Core315.classify_excess630
