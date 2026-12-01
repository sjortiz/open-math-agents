import FormalConjectures.ErdosProblems.«99»
import Mathlib.Analysis.Convex.Radon

/-! A finite distance bound from affine dependence and its planar application. -/

namespace Erdos99

open Finset Metric EuclideanGeometry
open scoped InnerProductSpace

section InnerProduct

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem squaredDistanceEnergy (s : Finset ι) (x : ι → E) (a b : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, a i * b j * dist (x i) (x j) ^ 2) =
      (∑ i ∈ s, a i * ‖x i‖ ^ 2) * (∑ j ∈ s, b j) +
      (∑ i ∈ s, a i) * (∑ j ∈ s, b j * ‖x j‖ ^ 2) -
      2 * ⟪(∑ i ∈ s, a i • x i), (∑ j ∈ s, b j • x j)⟫_ℝ := by
  rw [sum_inner]
  simp only [dist_eq_norm, norm_sub_sq_real, mul_add, mul_sub, sum_add_distrib,
    sum_sub_distrib, real_inner_smul_left, inner_sum, real_inner_smul_right]
  rw [sum_mul, sum_mul, mul_sum]
  have h₁ (i : ι) : (∑ j ∈ s, a i * b j * ‖x i‖ ^ 2) =
      (a i * ‖x i‖ ^ 2) * ∑ j ∈ s, b j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have h₂ (i : ι) : (∑ j ∈ s, a i * b j * ‖x j‖ ^ 2) =
      a i * ∑ j ∈ s, b j * ‖x j‖ ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have h₃ (i : ι) : (∑ j ∈ s, a i * b j * (2 * ⟪x i, x j⟫_ℝ)) =
      ∑ j ∈ s, 2 * (a i * (b j * ⟪x i, x j⟫_ℝ)) := by
    apply sum_congr rfl
    intro j _
    ring
  simp only [h₁, h₂, h₃, ← mul_sum]
  have hi (i : ι) : (∑ j ∈ s, b j * (a i * ⟪x i, x j⟫_ℝ)) =
      a i * ∑ j ∈ s, b j * ⟪x i, x j⟫_ℝ := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp only [hi]
  ring

omit [InnerProductSpace ℝ E] in
private theorem selfEnergy_gap [DecidableEq ι] (s : Finset ι) (x : ι → E)
    (w : ι → ℝ) (D : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * dist (x i) (x j) ^ 2) +
      (∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else w i * w j * (D - dist (x i) (x j) ^ 2)) =
      D * ((∑ i ∈ s, w i) ^ 2 - ∑ i ∈ s, w i ^ 2) := by
  rw [← sum_add_distrib]
  calc
    _ = ∑ i ∈ s, D * (w i * (∑ j ∈ s, w j) - w i ^ 2) := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_add_distrib]
      rw [← sum_erase_add s
        (fun j => w i * w j * dist (x i) (x j) ^ 2 +
          if i = j then 0 else w i * w j * (D - dist (x i) (x j) ^ 2)) hi]
      simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        ite_true, add_zero]
      calc
        _ = ∑ j ∈ s.erase i, w i * w j * D := by
          apply sum_congr rfl
          intro j hj
          rw [if_neg (ne_of_mem_erase hj).symm]
          ring
        _ = _ := by
          simp only [← sum_mul, ← mul_sum]
          rw [← sum_erase_add s w hi]
          ring
    _ = _ := by rw [← mul_sum, sum_sub_distrib, ← sum_mul]; ring

omit [InnerProductSpace ℝ E] in
private theorem selfEnergy_slack_nonneg [DecidableEq ι] (x : ι → E)
    (w : ι → ℝ) (D : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hD : ∀ i j, dist (x i) (x j) ^ 2 ≤ D) (i j : ι) :
    0 ≤ if i = j then 0 else w i * w j * (D - dist (x i) (x j) ^ 2) := by
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (hw i) (hw j)) (sub_nonneg.mpr (hD i j))

set_option maxHeartbeats 700000 in
private theorem affineDependent_separation_and_sign [Fintype ι] (x : ι → E)
    (dep : ¬ AffineIndependent ℝ x)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j))
    {D : ℝ} (hD₀ : 0 ≤ D) (hD : ∀ i j, dist (x i) (x j) ^ 2 ≤ D) :
    ((Fintype.card ι : ℝ) ≤ ((Fintype.card ι : ℝ) - 2) * D) ∧
      (Fintype.card ι = 4 → D = 2 → ∃ sign : ι → Bool,
        (univ.filter fun i => sign i).card = 2 ∧
        ∀ i j, i ≠ j → dist (x i) (x j) ^ 2 = if sign i = sign j then 2 else 1) := by
  classical
  rw [affineIndependent_iff] at dep
  push Not at dep
  obtain ⟨s₀, w, hsum₀, hvec₀, k, hk₀, hk'⟩ := dep
  let s := s₀.filter fun i => w i ≠ 0
  have hk : k ∈ s := mem_filter.mpr ⟨hk₀, hk'⟩
  have hsum : ∑ i ∈ s, w i = 0 := by
    rw [show (∑ i ∈ s, w i) = ∑ i ∈ s₀, w i from sum_subset (filter_subset _ _)
      (fun i hi hn => not_ne_iff.mp (fun h => hn (mem_filter.mpr ⟨hi, h⟩)))]
    exact hsum₀
  have hvec : ∑ i ∈ s, w i • x i = 0 := by
    rw [show (∑ i ∈ s, w i • x i) = ∑ i ∈ s₀, w i • x i from sum_subset (filter_subset _ _)
      (fun i hi hn => by
        have hzero : w i = 0 := not_ne_iff.mp (fun h => hn (mem_filter.mpr ⟨hi, h⟩))
        simp [hzero])]
    exact hvec₀
  let a (i : ι) := max (w i) 0
  let b (i : ι) := max (-w i) 0
  have ha (i : ι) : 0 ≤ a i := le_max_right _ _
  have hb (i : ι) : 0 ≤ b i := le_max_right _ _
  have hab (i : ι) : a i * b i = 0 := by
    by_cases hi : 0 ≤ w i
    · simp [b, max_eq_right (neg_nonpos.mpr hi)]
    · simp [a, max_eq_right (le_of_not_ge hi)]
  have hw (i : ι) : a i - b i = w i := by
    by_cases hi : 0 ≤ w i
    · simp [a, b, max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
    · have hi' : w i ≤ 0 := le_of_not_ge hi
      simp [a, b, max_eq_right hi', max_eq_left (neg_nonneg.mpr hi')]
  have hmass : ∑ i ∈ s, a i = ∑ i ∈ s, b i := by
    have hz : (∑ i ∈ s, a i) - (∑ i ∈ s, b i) = 0 := by
      rw [← sum_sub_distrib]
      simpa only [hw] using hsum
    linarith
  have hmean : (∑ i ∈ s, a i • x i) = ∑ i ∈ s, b i • x i := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    simpa only [← sub_smul, hw] using hvec
  let m := ∑ i ∈ s, a i
  have hmp : 0 < m := by
    rcases lt_or_gt_of_ne hk' with hneg | hpos
    · rw [show m = ∑ i ∈ s, b i from hmass]
      exact sum_pos' (fun i _ => hb i) ⟨k, hk, lt_max_of_lt_left (neg_pos.mpr hneg)⟩
    · exact sum_pos' (fun i _ => ha i) ⟨k, hk, lt_max_of_lt_left hpos⟩
  have hcross : m ^ 2 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * b j * dist (x i) (x j) ^ 2 := by
    calc
      m ^ 2 = ∑ i ∈ s, ∑ j ∈ s, a i * b j := by
        simp only [← mul_sum, ← sum_mul, ← hmass, m, pow_two]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        by_cases hij : i = j
        · subst j
          simp [hab]
        · have hs := sep i j hij
          have hsq : 1 ≤ dist (x i) (x j) ^ 2 := by nlinarith
          simpa using mul_le_mul_of_nonneg_left hsq (mul_nonneg (ha i) (hb j))
  let gap (u : ι → ℝ) (i j : ι) :=
    if i = j then 0 else u i * u j * (D - dist (x i) (x j) ^ 2)
  have gap_nonneg (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (i j : ι) : 0 ≤ gap u i j :=
    selfEnergy_slack_nonneg x u D hu hD i j
  have haa := selfEnergy_gap s x a D
  have hbb := selfEnergy_gap s x b D
  simp only [← hmass] at hbb
  change _ + (∑ i ∈ s, ∑ j ∈ s, gap a i j) = D * (m ^ 2 - ∑ i ∈ s, a i ^ 2) at haa
  change _ + (∑ i ∈ s, ∑ j ∈ s, gap b i j) = D * (m ^ 2 - ∑ i ∈ s, b i ^ 2) at hbb
  have hga : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, gap a i j :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => gap_nonneg a ha i j
  have hgb : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, gap b i j :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => gap_nonneg b hb i j
  have henergy :
      2 * (∑ i ∈ s, ∑ j ∈ s, a i * b j * dist (x i) (x j) ^ 2) =
        (∑ i ∈ s, ∑ j ∈ s, a i * a j * dist (x i) (x j) ^ 2) +
        (∑ i ∈ s, ∑ j ∈ s, b i * b j * dist (x i) (x j) ^ 2) := by
    rw [squaredDistanceEnergy, squaredDistanceEnergy s x a a,
      squaredDistanceEnergy s x b b, ← hmass, ← hmean]
    ring
  let S := ∑ i ∈ s, a i ^ 2 + ∑ i ∈ s, b i ^ 2
  have hbound : 2 * m ^ 2 ≤ D * (2 * m ^ 2 - S) := by
    dsimp [S]
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => a i + b i)
  have hsq (i : ι) : (a i + b i) ^ 2 = a i ^ 2 + b i ^ 2 := by
    calc
      _ = a i ^ 2 + 2 * (a i * b i) + b i ^ 2 := by ring
      _ = _ := by simp [hab]
  simp only [sum_add_distrib, ← hmass, hsq] at hcs
  change (m + m) ^ 2 ≤ (s.card : ℝ) * S at hcs
  have hS : 0 ≤ S := add_nonneg (sum_nonneg fun i _ => sq_nonneg (a i))
    (sum_nonneg fun i _ => sq_nonneg (b i))
  have hc : (s.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast s.card_le_univ
  have hcs' : 4 * m ^ 2 ≤ (Fintype.card ι : ℝ) * S := by
    have hcard := mul_le_mul_of_nonneg_right hc hS
    nlinarith
  have hmain := mul_le_mul_of_nonneg_left hbound (show 0 ≤ (Fintype.card ι : ℝ) by positivity)
  have hmul := mul_le_mul_of_nonneg_left hcs' hD₀
  constructor
  · by_contra! hbad
    have hbad' := mul_lt_mul_of_pos_right hbad (show 0 < m ^ 2 by positivity)
    nlinarith only [hmain, hmul, hbad']
  · intro hfour htwo
    have hsharp : m ^ 2 = S := by
      have hlower : m ^ 2 ≤ S := by
        have hc' : (Fintype.card ι : ℝ) = 4 := by exact_mod_cast hfour
        rw [hc'] at hcs'
        linarith
      rw [htwo] at hbound
      linarith
    have hs4 : s.card = Fintype.card ι := by
      apply le_antisymm s.card_le_univ
      by_contra! hn
      have hn' : (s.card : ℝ) < 4 := by rw [hfour] at hn; exact_mod_cast hn
      have hlt := mul_lt_mul_of_pos_right hn' (show 0 < S by rw [← hsharp]; positivity)
      nlinarith only [hcs, hsharp, hlt]
    have hsAll : s = univ := eq_univ_of_card s hs4
    have hzeroA : ∑ i ∈ s, ∑ j ∈ s, gap a i j = 0 := by
      rw [htwo] at haa hbb
      dsimp [S] at hsharp
      linarith only [haa, hbb, henergy, hcross, hga, hgb, hsharp]
    have hzeroB : ∑ i ∈ s, ∑ j ∈ s, gap b i j = 0 := by
      rw [htwo] at haa hbb
      dsimp [S] at hsharp
      linarith only [haa, hbb, henergy, hcross, hga, hgb, hsharp]
    have hzeroOf (u : ι → ℝ) (hn : ∀ i, 0 ≤ u i)
        (hz : ∑ i ∈ s, ∑ j ∈ s, gap u i j = 0) (i j : ι) : gap u i j = 0 := by
      have hi : i ∈ s := hsAll ▸ mem_univ i
      have hj : j ∈ s := hsAll ▸ mem_univ j
      have hzᵢ := (sum_eq_zero_iff_of_nonneg (fun k _ => sum_nonneg fun l _ =>
        gap_nonneg u hn k l)).mp hz i hi
      exact (sum_eq_zero_iff_of_nonneg (fun l _ => gap_nonneg u hn i l)).mp hzᵢ j hj
    have hw_ne (i : ι) : w i ≠ 0 := (mem_filter.mp
      (show i ∈ s from hsAll ▸ mem_univ i)).2
    have hhalf (i : ι) : a i + b i = m / 2 := by
      have hsum_sq : ∑ j ∈ s, (a j + b j - m / 2) ^ 2 = 0 := by
        have heq (j : ι) : (a j + b j - m / 2) ^ 2 =
            ((a j ^ 2 + b j ^ 2) - (a j + b j) * m) + (m / 2) ^ 2 := by
          nlinarith only [hsq j]
        simp only [heq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← hmass,
          sum_const, nsmul_eq_mul, hs4, hfour, Nat.cast_ofNat]
        change S - (m + m) * m + 4 * (m / 2) ^ 2 = 0
        nlinarith only [hsharp]
      have hz := (sum_eq_zero_iff_of_nonneg (fun j _ =>
        sq_nonneg (a j + b j - m / 2))).mp hsum_sq i (hsAll ▸ mem_univ i)
      nlinarith only [hz]
    let sign (i : ι) : Bool := decide (0 < w i)
    have hsignCard : (univ.filter fun i => sign i).card = 2 := by
      have hval (i : ι) : a i = if sign i = true then m / 2 else 0 := by
        by_cases hi : 0 < w i
        · have h := hhalf i
          have hb0 : b i = 0 := max_eq_right (neg_nonpos.mpr hi.le)
          rw [hb0, add_zero] at h
          simp [sign, hi, h]
        · simp [sign, hi, a, max_eq_right (le_of_not_gt hi)]
      have hcount := calc
        m = ∑ i ∈ univ, a i := by simp only [m, hsAll]
        _ = ∑ i ∈ univ, if sign i = true then m / 2 else 0 := by simp only [hval]
        _ = ((univ.filter fun i => sign i).card : ℝ) * (m / 2) := by
          rw [← sum_filter]
          simp
      have hmul : (((univ.filter fun i => sign i).card : ℝ) - 2) * m = 0 := by
        linarith only [hcount]
      have hcast : ((univ.filter fun i => sign i).card : ℝ) = 2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hmp.ne')
      exact_mod_cast hcast
    have hcrossGap (i j : ι) : a i * b j * (dist (x i) (x j) ^ 2 - 1) = 0 := by
      have hcrossEq : (∑ i ∈ s, ∑ j ∈ s, a i * b j * dist (x i) (x j) ^ 2) = m ^ 2 := by
        rw [htwo] at haa hbb
        dsimp [S] at hsharp
        nlinarith only [haa, hbb, henergy, hga, hgb, hsharp, hcross]
      have hz : ∑ i ∈ s, ∑ j ∈ s, a i * b j * (dist (x i) (x j) ^ 2 - 1) = 0 := by
        simp only [mul_sub, mul_one, sum_sub_distrib]
        rw [hcrossEq]
        simp only [← mul_sum, ← sum_mul, ← hmass, ← pow_two, m, sub_self]
      have hn (i j : ι) : 0 ≤ a i * b j * (dist (x i) (x j) ^ 2 - 1) := by
        by_cases hij : i = j
        · subst j
          simp [hab]
        · have h := sep i j hij
          exact mul_nonneg (mul_nonneg (ha i) (hb j)) (by nlinarith)
      have hzᵢ := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ =>
        hn i j)).mp hz i (hsAll ▸ mem_univ i)
      exact (sum_eq_zero_iff_of_nonneg (fun j _ => hn i j)).mp hzᵢ j (hsAll ▸ mem_univ j)
    have hpos (k : ι) (hk : 0 < w k) : 0 < a k := lt_max_of_lt_left hk
    have hneg (k : ι) (hk : ¬ 0 < w k) : 0 < b k :=
      lt_max_of_lt_left (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hk) (hw_ne k)))
    refine ⟨sign, hsignCard, ?_⟩
    intro i j hne
    by_cases hwi : 0 < w i <;> by_cases hwj : 0 < w j
    · simp only [sign, hwi, hwj, decide_true, ↓reduceIte]
      have hz := hzeroOf a ha hzeroA i j
      simp only [gap, if_neg hne, htwo] at hz
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
        (mul_pos (hpos i hwi) (hpos j hwj)).ne')).symm
    · simp only [sign, hwi, hwj, decide_true, decide_false, Bool.true_eq_false, ↓reduceIte]
      exact sub_eq_zero.mp ((mul_eq_zero.mp (hcrossGap i j)).resolve_left
        (mul_pos (hpos i hwi) (hneg j hwj)).ne')
    · simp only [sign, hwi, hwj, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [dist_comm]
      exact sub_eq_zero.mp ((mul_eq_zero.mp (hcrossGap j i)).resolve_left
        (mul_pos (hpos j hwj) (hneg i hwi)).ne')
    · simp only [sign, hwi, hwj, decide_false, ↓reduceIte]
      have hz := hzeroOf b hb hzeroB i j
      simp only [gap, if_neg hne, htwo] at hz
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
        (mul_pos (hneg i hwi) (hneg j hwj)).ne')).symm

/-- In an affinely dependent unit-separated family, a uniform squared-distance bound
is at least the family size divided by its size minus two, in cross-multiplied form. -/
theorem affineDependent_separation_bound [Fintype ι] (x : ι → E)
    (dep : ¬ AffineIndependent ℝ x)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j))
    {D : ℝ} (hD₀ : 0 ≤ D) (hD : ∀ i j, dist (x i) (x j) ^ 2 ≤ D) :
    (Fintype.card ι : ℝ) ≤ ((Fintype.card ι : ℝ) - 2) * D :=
  (affineDependent_separation_and_sign x dep sep hD₀ hD).1

end InnerProduct

private theorem planar_four_has_affine_dependence {ι : Type*} [Fintype ι]
    (x : ι → ℝ²) (hcard : Fintype.card ι = 4) : ¬ AffineIndependent ℝ x := by
  intro h
  have bound := h.card_le_finrank_succ
  rw [hcard] at bound
  have hspan := Submodule.finrank_le (vectorSpan ℝ (Set.range x))
  rw [finrank_euclideanSpace_fin] at hspan
  omega

/-- Every planar unit-separated set with at least four points has diameter at least √2. -/
theorem sqrtTwo_le_diameter_of_four {A : Finset ℝ²} (hcard : 4 ≤ A.card)
    (sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    Real.sqrt 2 ≤ diam (A : Set ℝ²) := by
  classical
  obtain ⟨B, hBA, hBcard⟩ := A.exists_subset_card_eq hcard
  let x : B → ℝ² := Subtype.val
  have hdep : ¬ AffineIndependent ℝ x :=
    planar_four_has_affine_dependence x ((Fintype.card_coe B).trans hBcard)
  have hi (i : B) : x i ∈ A := hBA i.property
  have hs (i j : B) (hij : i ≠ j) : 1 ≤ dist (x i) (x j) :=
    sep _ (hi i) _ (hi j) (fun h => hij (Subtype.ext h))
  have hb := A.finite_toSet.isBounded
  have hdist (i j : B) : dist (x i) (x j) ^ 2 ≤ diam (A : Set ℝ²) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hb (hi i) (hi j)) 2
  have h := affineDependent_separation_bound x hdep hs (sq_nonneg _) hdist
  rw [Fintype.card_coe, hBcard] at h
  norm_num at h
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_nonneg 2, diam_nonneg (s := (A : Set ℝ²))]

private def squareVertex (i : Fin 4) : ℝ² :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]] i

private theorem squareVertex_bounds (i j : Fin 4) (hij : i ≠ j) :
    1 ≤ dist (squareVertex i) (squareVertex j) ∧
      dist (squareVertex i) (squareVertex j) ≤ Real.sqrt 2 := by
  have hs : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  fin_cases i <;> fin_cases j <;>
    norm_num [squareVertex, EuclideanSpace.dist_eq, Fin.sum_univ_two, hs] at *

private theorem squareVertex_unit : dist (squareVertex 0) (squareVertex 1) = 1 := by
  norm_num [squareVertex, EuclideanSpace.dist_eq, Fin.sum_univ_two]

private theorem squareVertex_noTriangle (i j k : Fin 4) :
    ¬ FormsEquilateralTriangle (squareVertex i) (squareVertex j) (squareVertex k) := by
  have hs : Real.sqrt 2 ≠ 1 := by
    intro h
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [h] at hsq
    norm_num at hsq
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [FormsEquilateralTriangle, squareVertex, EuclideanSpace.dist_eq, Fin.sum_univ_two, hs]

/-- The known four-point optimum, with the square as a feasible witness for the exact objective. -/
theorem four_point_optimum :
    ∃ A : Finset ℝ², A.card = 4 ∧ HasMinDist1 A ∧
      diam (A : Set ℝ²) = Real.sqrt 2 ∧
      (∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, ¬ FormsEquilateralTriangle p q r) ∧
      IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
        {B : Finset ℝ² | B.card = 4 ∧ HasMinDist1 B} A := by
  classical
  let A : Finset ℝ² := Finset.univ.image squareVertex
  have hinj : Function.Injective squareVertex := by
    intro i j he
    by_contra hij
    have h := (squareVertex_bounds i j hij).1
    rw [he, dist_self] at h
    norm_num at h
  have hcard : A.card = 4 := by simp [A, Finset.card_image_of_injective, hinj]
  have hmem (i : Fin 4) : squareVertex i ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hsep : HasMinDist1 A := by
    refine ⟨?_, ⟨squareVertex 0, hmem 0, squareVertex 1, hmem 1, squareVertex_unit⟩⟩
    intro p hp q hq hpq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact (squareVertex_bounds i j (fun h => hpq (congrArg _ h))).1
  have hmin := sqrtTwo_le_diameter_of_four hcard.ge hsep.1
  have hmax : diam (A : Set ℝ²) ≤ Real.sqrt 2 := by
    apply diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
    intro p hp q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    by_cases h : i = j
    · subst j
      rw [dist_self]
      exact Real.sqrt_nonneg _
    · exact (squareVertex_bounds i j h).2
  have hd := le_antisymm hmax hmin
  refine ⟨A, hcard, hsep, hd, ?_, ?_⟩
  · intro p hp q hq r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
    exact squareVertex_noTriangle i j k
  · intro B hB
    change B.card = 4 ∧ HasMinDist1 B at hB
    change diam (A : Set ℝ²) ≤ diam (B : Set ℝ²)
    rw [hd]
    exact sqrtTwo_le_diameter_of_four hB.1.ge hB.2.1

/-- Every four-point diameter minimizer has precisely the distances of a unit square. -/
theorem four_point_optimum_distances {A : Finset ℝ²} (hcard : A.card = 4)
    (hsep : HasMinDist1 A)
    (hopt : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = 4 ∧ HasMinDist1 B} A) :
    ∃ sign : A → Bool,
      (univ.filter fun i => sign i).card = 2 ∧
      ∀ i j : A, i ≠ j → dist i.val j.val = if sign i = sign j then Real.sqrt 2 else 1 := by
  classical
  have hA4 := (Fintype.card_coe A).trans hcard
  let x : A → ℝ² := Subtype.val
  have hsep' (i j : A) (hij : i ≠ j) : 1 ≤ dist (x i) (x j) :=
    hsep.1 _ i.property _ j.property (fun he => hij (Subtype.ext he))
  obtain ⟨B, hBcard, hBsep, hBd, _, _⟩ := four_point_optimum
  have hle : diam (A : Set ℝ²) ≤ Real.sqrt 2 := by
    rw [← hBd]
    exact hopt (show B ∈ {X : Finset ℝ² | X.card = 4 ∧ HasMinDist1 X} from ⟨hBcard, hBsep⟩)
  have hdist (i j : A) : dist (x i) (x j) ^ 2 ≤ 2 := by
    have hupper := (dist_le_diam_of_mem A.finite_toSet.isBounded i.property j.property).trans hle
    have hs := pow_le_pow_left₀ dist_nonneg hupper 2
    rwa [Real.sq_sqrt (by norm_num)] at hs
  obtain ⟨sign, hsignCard, hsign⟩ := (affineDependent_separation_and_sign x
    (planar_four_has_affine_dependence x hA4) hsep' (by norm_num) hdist).2 hA4 rfl
  refine ⟨sign, hsignCard, ?_⟩
  intro i j hij
  have hsq := hsign i j hij
  have hn := dist_nonneg (x := x i) (y := x j)
  change dist (x i) (x j) = _
  by_cases he : sign i = sign j
  · rw [if_pos he] at hsq ⊢
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  · rw [if_neg he] at hsq ⊢
    nlinarith

/-- A four-point minimizer cannot contain a unit equilateral triangle. -/
theorem four_point_optimum_noTriangle {A : Finset ℝ²} (hcard : A.card = 4)
    (hsep : HasMinDist1 A)
    (hopt : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = 4 ∧ HasMinDist1 B} A) :
    ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, ¬ FormsEquilateralTriangle p q r := by
  obtain ⟨sign, _, hsign⟩ := four_point_optimum_distances hcard hsep hopt
  intro p hp q hq r hr ⟨hpq, hqr, hpr⟩
  have hne (i j : A) (hunit : dist i.val j.val = 1) : sign i ≠ sign j := by
    have hneq : i ≠ j := by
      rintro rfl
      norm_num at hunit
    intro heq
    have h := hsign i j hneq
    rw [if_pos heq, hunit] at h
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← h] at hs
    norm_num at hs
  have no3 (a b c : Bool) : a ≠ b → b ≠ c → a ≠ c → False := by
    cases a <;> cases b <;> cases c <;> simp
  exact no3 _ _ _ (hne ⟨p, hp⟩ ⟨q, hq⟩ hpq) (hne ⟨q, hq⟩ ⟨r, hr⟩ hqr)
    (hne ⟨p, hp⟩ ⟨r, hr⟩ hpr)

#print axioms affineDependent_separation_bound
#print axioms four_point_optimum
#print axioms four_point_optimum_distances
#print axioms four_point_optimum_noTriangle

end Erdos99
