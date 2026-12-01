import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! A two-sided Hoeffding bound for empirical frequencies on a finite uniform space. -/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

theorem sampler_row_tail {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (f : α → ℝ) (hf : Measurable f)
    (hb : ∀ a, f a ∈ Set.Icc 0 1) (k : ℕ) (hk : 0 < k) :
    (Measure.pi (fun _ : Fin k => ν)).real
      {ω | 1 / 6 ≤ |(∑ i, f (ω i)) / (k : ℝ) - ∫ a, f a ∂ν|} ≤
    2 * Real.exp (-(k : ℝ) / 18) := by
  classical
  let μ := Measure.pi (fun _ : Fin k => ν)
  let m := ∫ a, f a ∂ν
  let X := fun (i : Fin k) (ω : Fin k → α) => f (ω i) - m
  let S := fun ω => ∑ i, X i ω
  have hind : iIndepFun X μ := iIndepFun_pi (X := fun _ => fun a => f a - m)
    (fun _ => (hf.sub_const _).aemeasurable)
  have hsg (i : Fin k) : HasSubgaussianMGF (X i) (1/4) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ)
      (X := fun ω => f (ω i)) (a := 0) (b := 1)
      (hf.comp (measurable_pi_apply i)).aemeasurable (ae_of_all _ fun ω => hb (ω i))
    have he : (∫ ω, f (ω i) ∂μ) = m := integral_comp_eval hf.aestronglyMeasurable
    rw [he] at h
    norm_num at h
    exact h
  have hs : HasSubgaussianMGF S (∑ _ : Fin k, (1/4 : ℝ≥0)) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hind (fun i _ => hsg i)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos : 0 ≤ (k : ℝ)/6 := by positivity
  have hu := hs.measure_ge_le hpos
  have hl := hs.neg.measure_ge_le hpos
  have he : -((k : ℝ)/6)^2 / (2 * (∑ _ : Fin k, (1/4 : ℝ))) =
      -(k : ℝ)/18 := by
    simp
    field_simp
    ring
  push_cast at hu hl
  rw [he] at hu hl
  apply le_trans (measureReal_mono (μ := μ) (s₂ := {ω | (k : ℝ)/6 ≤ S ω} ∪ {ω | (k : ℝ)/6 ≤ (-S) ω}) ?_)
  · exact (measureReal_union_le _ _).trans (by linarith)
  · intro ω hω
    change 1/6 ≤ |(∑ i, f (ω i)) / (k : ℝ) - m| at hω
    change (k : ℝ)/6 ≤ S ω ∨ (k : ℝ)/6 ≤ -(S ω)
    simp only [S, X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rcases le_abs.mp hω with h | h
    · left
      have := (le_div_iff₀ hk').mp (show 1/6 + m ≤ (∑ i, f (ω i)) / (k : ℝ) by linarith)
      linarith
    · right
      have := (div_le_iff₀ hk').mp (show (∑ i, f (ω i)) / (k : ℝ) ≤ m - 1/6 by linarith)
      linarith

#print axioms sampler_row_tail

theorem sampler_uniform_row_tail {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (s : Finset α) (k : ℕ) (hk : 0 < k) :
    (Measure.pi (fun _ : Fin k => (PMF.uniformOfFintype α).toMeasure)).real
      {ω | 1 / 6 ≤ |((Finset.univ.filter fun i => ω i ∈ s).card : ℝ) / k -
        (s.card : ℝ) / Fintype.card α|} ≤ 2 * Real.exp (-(k : ℝ) / 18) := by
  classical
  let ν := (PMF.uniformOfFintype α).toMeasure
  let f : α → ℝ := (s : Set α).indicator (fun _ => 1)
  have h := sampler_row_tail ν f (fun _ _ => MeasurableSet.of_discrete) (by
    intro a
    by_cases ha : a ∈ s <;> simp [f, ha]) k hk
  have hm : (∫ a, f a ∂ν) = (s.card : ℝ) / Fintype.card α := by
    simp only [f, integral_indicator MeasurableSet.of_discrete, setIntegral_const,
      smul_eq_mul, mul_one, measureReal_def, ν,
      PMF.toMeasure_uniformOfFintype_apply (s : Set α) MeasurableSet.of_discrete,
      ENNReal.toReal_div, ENNReal.toReal_natCast]
    congr 2
    exact Fintype.card_congr (Equiv.refl ↥s) |>.trans (Fintype.card_coe s)
  rw [hm] at h
  simpa [f, Set.indicator, Finset.sum_boole] using h

#print axioms sampler_uniform_row_tail
