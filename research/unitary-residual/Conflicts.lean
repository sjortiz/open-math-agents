import Residual

/-!
# Forced prime paths for squarefree residuals

A prime outside the terminal denominator must be included whenever it divides
the starting integer or a forced prime's successor. The valuation ledger
then certifies failure if those contributions cannot fit the target.
-/

namespace UnitaryResidual

open scoped BigOperators

inductive Forced (u v : ℕ) : ℕ → Prop
  | seed {p : ℕ} (prime : p.Prime) (outside : ¬ p ∣ v) (dvd : p ∣ u) : Forced u v p
  | next {p q : ℕ} (source : Forced u v q) (prime : p.Prime)
      (outside : ¬ p ∣ v) (dvd : p ∣ 1 + q) : Forced u v p

theorem mem_of_external_factor {u v p : ℕ} {S : Finset ℕ} (h : Solution u v S)
    (hp : p.Prime) (hout : ¬ p ∣ v) (hd : p ∣ u * ∏ q ∈ S, (1 + q)) :
    p ∈ S := by
  have he := h.2
  unfold Balance at he
  rw [he] at hd
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp
    ((hp.dvd_mul.mp hd).resolve_left hout)
  exact ((Nat.prime_dvd_prime_iff_eq hp (h.1 q hq).1).mp hpq) ▸ hq

theorem forced_mem {u v p : ℕ} {S : Finset ℕ} (h : Solution u v S)
    (forced : Forced u v p) : p ∈ S := by
  induction forced with
  | seed hp hv hd => exact mem_of_external_factor h hp hv (dvd_mul_of_dvd_left hd _)
  | next _ hp hv hd ih =>
    exact mem_of_external_factor h hp hv
      (dvd_mul_of_dvd_right (hd.trans (Finset.dvd_prod_of_mem (fun q => 1 + q) ih)) _)

theorem valuation_with_forced_row {u v p q : ℕ} {S : Finset ℕ}
    (hu : 0 < u) (hv : 0 < v) (hp : p.Prime) (h : Solution u v S)
    (hq : Forced u v q) :
    u.factorization p + (1 + q).factorization p ≤
      v.factorization p + if p ∈ S then 1 else 0 := by
  rw [← valuation_ledger hu hv hp h]
  exact Nat.add_le_add_left
    (Finset.single_le_sum (fun i _ => Nat.zero_le ((1 + i).factorization p)) (forced_mem h hq)) _

/-- The forced row spends an additional copy of a prime whose terminal
valuation has already been supplied by the start state. -/
theorem no_solution_of_overshoot {u v p q : ℕ} (hu : 0 < u) (hv : 0 < v) (hp : p.Prime)
    (hq : Forced u v q) (hd : p ∣ 1 + q)
    (hlarge : v.factorization p + 1 ≤ u.factorization p) :
    ¬ ∃ S, Solution u v S := by
  rintro ⟨S, hS⟩
  have h := valuation_with_forced_row hu hv hp hS hq
  have hpos := hp.factorization_pos_of_dvd (by omega : 1 + q ≠ 0) hd
  split_ifs at h <;> omega

/-- If a prime is reserved for the core, the squarefree support has no extra slot. -/
theorem contradiction_of_reserved_slot {u v p q : ℕ} {S : Finset ℕ} (hu : 0 < u)
    (hv : 0 < v) (hp : p.Prime) (hS : Solution u v S) (hnot : p ∉ S)
    (hq : Forced u v q) (hd : p ∣ 1 + q)
    (hlarge : v.factorization p ≤ u.factorization p) : False := by
  have h := valuation_with_forced_row hu hv hp hS hq
  simp only [hnot, if_false, add_zero] at h
  have hpos := hp.factorization_pos_of_dvd (by omega : 1 + q ≠ 0) hd
  omega

/-- A forward path consumes a copy of every prime that it supplies.
An exterior prime already supplied by the seed cannot also be supplied by such a row. -/
theorem no_solution_of_duplicate {u v p q : ℕ} (hu : 0 < u) (hv : 0 < v) (hp : p.Prime)
    (hout : ¬ p ∣ v) (hstart : p ∣ u) (hq : Forced u v q) (hrow : p ∣ 1 + q) :
    ¬ ∃ S, Solution u v S := by
  apply no_solution_of_overshoot hu hv hp hq hrow
  rw [Nat.factorization_eq_zero_of_not_dvd hout, zero_add]
  exact hp.factorization_pos_of_dvd hu.ne' hstart

theorem seed_factor_of_residue {a t r m : ℕ}
    (hcycle : (2 : ℕ) ^ t ≡ 1 [MOD m]) (hrem : m ∣ 2 ^ r + 1) (ha : a % t = r) :
    m ∣ 2 ^ a + 1 := by
  have hmul := ((hcycle.pow (a / t)).mul_left ((2 : ℕ) ^ r))
  have he : (2 : ℕ) ^ a ≡ 2 ^ r [MOD m] := by
    simpa only [← pow_mul, one_pow, mul_one, ← pow_add, ← ha, Nat.mod_add_div] using hmul
  have hemod : (2 ^ a + 1) % m = (2 ^ r + 1) % m := he.add_right 1
  exact Nat.dvd_iff_mod_eq_zero.mpr (hemod.trans (Nat.mod_eq_zero_of_dvd hrem))

end UnitaryResidual
