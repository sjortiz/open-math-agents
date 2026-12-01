import Residual

/-!
# Connect the residual answer to the registered unitary divisor sum

Accepting a residual builds an actual unitary perfect number, and applying
the algorithm to the registered decomposition recovers the original number.
-/

namespace UnitaryResidual

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2
  (decompose sum_udiv_eq_prod sum_udiv_eq_sum_proper_add)

theorem numerator_mul_prime {b p : ℕ} (hb : 0 < b) (hp : p.Prime) (hnot : ¬ p ∣ b) :
    unitaryNumerator (b * p) = unitaryNumerator b * (1 + p) := by
  have hmem : p ∉ b.primeFactors := fun h => hnot (Nat.dvd_of_mem_primeFactors h)
  have hfin : (b * p).primeFactors = insert p b.primeFactors := by
    rw [Nat.primeFactors_mul hb.ne' hp.ne_zero, hp.primeFactors]
    simp
  have hfact : (b * p).factorization p = 1 := by
    rw [Nat.factorization_mul hb.ne' hp.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot, hp.factorization_self, zero_add]
  have hsame : ∀ q ∈ b.primeFactors, (b * p).factorization q = b.factorization q := by
    intro q hq
    have hn : ¬ q ∣ p := by
      intro hd
      have hqp := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp).mp hd
      exact hmem (hqp ▸ hq)
    rw [Nat.factorization_mul hb.ne' hp.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
  unfold unitaryNumerator
  rw [hfin, Finset.prod_insert hmem, hfact, pow_one, Nat.mul_comm (1 + p)]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  rw [hsame q hq]

theorem numerator_completion {b : ℕ} (hb : 0 < b) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) :
    unitaryNumerator (b * ∏ p ∈ S, p) = unitaryNumerator b * ∏ p ∈ S, (1 + p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hn ih =>
    obtain ⟨hp, hpb⟩ := hS p (Finset.mem_insert_self _ _)
    have hT : ∀ q ∈ T, q.Prime ∧ ¬ q ∣ b :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hbp : 0 < b * ∏ q ∈ T, q :=
      Nat.mul_pos hb (Finset.prod_pos fun q hq => (hT q hq).1.pos)
    have hnot : ¬ p ∣ b * ∏ q ∈ T, q := by
      intro h
      obtain ⟨q, hq, hd⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp
        ((hp.dvd_mul.mp h).resolve_left hpb)
      exact hn ((Nat.prime_dvd_prime_iff_eq hp (hT q hq).1).mp hd ▸ hq)
    rw [Finset.prod_insert hn, Finset.prod_insert hn]
    rw [show b * (p * ∏ q ∈ T, q) = (b * ∏ q ∈ T, q) * p by ac_rfl,
      numerator_mul_prime hbp hp hnot, ih hT]
    ac_rfl

theorem perfect_of_balance {b : ℕ} (hb : 0 < b) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) (hbal : Balance (unitaryNumerator b) (2 * b) S) :
    Erdos1052.IsUnitaryPerfect (b * ∏ p ∈ S, p) := by
  let n := b * ∏ p ∈ S, p
  have hn : 0 < n := Nat.mul_pos hb (Finset.prod_pos fun p hp => (hS p hp).1.pos)
  have hu : unitaryNumerator n = 2 * n := by
    dsimp [n]
    rw [numerator_completion hb hS, ← Nat.mul_assoc]
    exact hbal
  refine ⟨?_, hn⟩
  have hsum := sum_udiv_eq_prod hn.ne'
  rw [sum_udiv_eq_sum_proper_add hn.ne'] at hsum
  change (∑ d ∈ Erdos1052.properUnitaryDivisors n, d) + n = unitaryNumerator n at hsum
  change (∑ d ∈ Erdos1052.properUnitaryDivisors n, d) = n
  omega

theorem accepted_witness {a c : ℕ} (hc : 0 < c) (h : passes a c = true) :
    let b := 2 ^ a * c
    ∃ S : Finset ℕ,
      complete (unitaryNumerator b) (2 * b) = some S ∧
      Erdos1052.IsUnitaryPerfect (b * ∏ p ∈ S, p) := by
  obtain ⟨ha, S, hcard, hI, hprime, hbal⟩ := (passes_iff hc).mp h
  let b := 2 ^ a * c
  have hb : 0 < b := by dsimp [b]; positivity
  have hu : 0 < unitaryNumerator b := Finset.prod_pos (fun _ _ => by positivity)
  have hs : Solution (unitaryNumerator b) (2 * b) S := by
    refine ⟨fun p hp => ⟨(hprime p hp).1, ?_⟩, hbal⟩
    have hlo := (Finset.mem_Icc.mp (hI hp)).1
    omega
  exact ⟨S, (complete_iff hu (by positivity)).mpr hs, perfect_of_balance hb hprime hbal⟩

theorem recover_existing {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let c := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ^ n.factorization p
    let b := 2 ^ n.factorization 2 * c
    ∃ S : Finset ℕ, complete (unitaryNumerator b) (2 * b) = some S ∧
      n = b * ∏ p ∈ S, p := by
  intro c b
  obtain ⟨hc, hpower, S, hI, hP, hbal, hval, hcard⟩ := decompose hn
  have hcpos : 0 < c := by
    obtain ⟨i, hi⟩ := hc
    change c = 2 * i + 1 at hi
    omega
  have hb : 0 < b := by dsimp [b]; positivity
  have hu : 0 < unitaryNumerator b := Finset.prod_pos (fun _ _ => by positivity)
  have hs : Solution (unitaryNumerator b) (2 * b) S := by
    refine ⟨fun p hp => ⟨(hP p hp).1, ?_⟩, hbal⟩
    have hlo := (Finset.mem_Icc.mp (hI hp)).1
    omega
  exact ⟨S, (complete_iff hu (by positivity)).mpr hs, hval⟩

#print axioms perfect_of_balance
#print axioms accepted_witness
#print axioms recover_existing

end UnitaryResidual
