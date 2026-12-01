import Mathlib

/-! A finite union bound over all inputs of a fixed binary length. -/

namespace SimultaneousSampling

open MeasureTheory
open scoped BigOperators

/-- The union bound over all length-n inputs is strictly below one at this sample size. -/
theorem total_tail_lt_one (n : ℕ) :
    (2:ℝ)^n * (2 * Real.exp (-(36 * (n+1) : ℕ) / (18:ℝ))) < 1 := by
  have he : (2 : ℝ) < Real.exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
  have hp : (2:ℝ)^(n+1) < (Real.exp 2)^(n+1) :=
    pow_lt_pow_left₀ he (by norm_num) (by omega)
  have harg : -((36 * (n + 1) : ℕ) : ℝ) / 18 = -((n+1 : ℕ) * (2:ℝ)) := by push_cast; ring
  rw [harg, Real.exp_neg, Real.exp_nat_mul]
  calc
    (2:ℝ)^n * (2 * ((Real.exp 2)^(n+1))⁻¹) =
        2^(n+1) / (Real.exp 2)^(n+1) := by rw [pow_succ (2:ℝ)]; ring
    _ < 1 := (div_lt_one (by positivity)).2 hp

/-- There is one outcome avoiding every bad event when each row has the stated tail bound. -/
theorem exists_avoiding_rows {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (bad : (Fin n → Bool) → Set Ω)
    (tail : ∀ x, μ.real (bad x) ≤ 2 * Real.exp (-(36 * (n+1) : ℕ) / (18:ℝ))) :
    ∃ ω, ∀ x, ω ∉ bad x := by
  classical
  have h : μ.real (⋃ x, bad x) < 1 := calc
    _ ≤ ∑ x, μ.real (bad x) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _ : Fin n → Bool, (2 * Real.exp (-(36 * (n+1) : ℕ) / (18:ℝ))) :=
      Finset.sum_le_sum (fun x _ => tail x)
    _ = _ := by simp
    _ < 1 := total_tail_lt_one n
  by_contra! all
  have covers : (⋃ x, bad x) = Set.univ := Set.eq_univ_of_forall fun ω =>
    Set.mem_iUnion.mpr (all ω)
  simp [covers] at h

#print axioms total_tail_lt_one
#print axioms exists_avoiding_rows

end SimultaneousSampling
