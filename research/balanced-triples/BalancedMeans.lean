import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Equal-size minimum sum-of-squares clustering

On the real line, consecutive equal-size blocks of the sorted data minimize
the sum of squared distances to the group means. Applying this result
independently in each coordinate gives a lower bound in Euclidean space.
Any feasible partition attaining that bound is globally optimal.
-/

namespace BalancedMeans

open scoped BigOperators

/-- A bijection assigns each observation to exactly one of the equal-size groups. -/
abbrev Layout (groups size : ℕ) := Fin groups × Fin size ≃ Fin (groups * size)

variable {groups size : ℕ}

/-- Consecutive blocks in input order. Slot j in block i uses observation i * size + j. -/
abbrev blocks : Layout groups size := finProdFinEquiv

noncomputable def means (x : Fin (groups * size) → ℝ) (p : Layout groups size) (i : Fin groups) : ℝ :=
  (∑ j, x (p (i, j))) / size

noncomputable def cost (x : Fin (groups * size) → ℝ) (p : Layout groups size) (c : Fin groups → ℝ) : ℝ :=
  ∑ i, ∑ j, (x (p (i, j)) - c i) ^ 2

noncomputable def energy (x : Fin (groups * size) → ℝ) (p : Layout groups size) : ℝ :=
  cost x p (means x p)

private theorem mean_minimizes {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (c : ℝ) :
    (∑ i, (v i - (∑ j, v j) / m) ^ 2) ≤ ∑ i, (v i - c) ^ 2 := by
  let a : ℝ := (∑ j, v j) / m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have sum_eq : (∑ i, v i) = m * a := by
    dsimp [a]
    field_simp
  have expand (t : ℝ) : (∑ i, (v i - t) ^ 2) =
      (∑ i, v i ^ 2) - (∑ i, v i) * (2 * t) + m * t ^ 2 := by
    calc
      _ = ∑ i, (v i ^ 2 - v i * (2 * t) + t ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, nsmul_eq_mul]
  change (∑ i, (v i - a) ^ 2) ≤ _
  rw [expand, expand, sum_eq]
  nlinarith [mul_nonneg hm'.le (sq_nonneg (a - c))]

private theorem ordered_assignment {n : ℕ} (x c : Fin n → ℝ) (hx : Monotone x)
    (hc : Monotone c) (σ : Equiv.Perm (Fin n)) :
    (∑ i, (x i - c i) ^ 2) ≤ ∑ i, (x (σ i) - c i) ^ 2 := by
  have cross := (hx.monovary hc).sum_comp_perm_mul_le_sum_mul (σ := σ)
  have squares : (∑ i, x (σ i) ^ 2) = ∑ i, x i ^ 2 := Equiv.sum_comp σ (fun i => x i ^ 2)
  have expand (y : Fin n → ℝ) : (∑ i, (y i - c i) ^ 2) =
      (∑ i, y i ^ 2) - 2 * (∑ i, y i * c i) + ∑ i, c i ^ 2 := by
    simp [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rw [expand x, expand (fun i => x (σ i)), squares]
  linarith

/-- On a sorted line, consecutive blocks with their own means outperform or tie
every partition of the same block size, even with freely chosen centers. -/
theorem sorted_blocks_le_cost (hs : 0 < size) (x : Fin (groups * size) → ℝ)
    (hx : Monotone x) (p : Layout groups size) (c : Fin groups → ℝ) :
    energy x blocks ≤ cost x p c := by
  classical
  let τ := Tuple.sort c
  let z := c ∘ τ
  let slot := fun t : Fin (groups * size) => z (blocks.symm t).1
  have hslot : Monotone slot := by
    intro u v huv
    apply Tuple.monotone_sort c
    exact Nat.div_le_div_right (show u.val ≤ v.val from huv)
  let reorder := (τ.prodCongr (Equiv.refl (Fin size))).trans p
  let σ := blocks.symm.trans reorder
  have rearranged := ordered_assignment x slot hx hslot σ
  rw [← blocks.sum_comp (fun i => (x i - slot i) ^ 2),
      ← blocks.sum_comp (fun i => (x (σ i) - slot i) ^ 2),
      Fintype.sum_prod_type, Fintype.sum_prod_type] at rearranged
  simp only [slot, σ, Equiv.trans_apply, Equiv.symm_apply_apply] at rearranged
  calc
    energy x blocks ≤ cost x blocks z := by
      unfold energy cost
      apply Finset.sum_le_sum
      intro i _
      exact mean_minimizes hs (fun j => x (blocks (i, j))) (z i)
    _ ≤ cost x reorder z := rearranged
    _ = cost x p c := Equiv.sum_comp τ (fun i => ∑ j, (x (p (i, j)) - c i) ^ 2)

/-- Sorting arbitrary input and taking consecutive blocks gives a global minimizer. -/
theorem sort_then_block_optimal (hs : 0 < size) (x : Fin (groups * size) → ℝ)
    (p : Layout groups size) :
    energy x (blocks.trans (Tuple.sort x)) ≤ energy x p := by
  let σ := Tuple.sort x
  have h := sorted_blocks_le_cost hs (x ∘ σ) (Tuple.monotone_sort x)
    (p.trans σ.symm) (means x p)
  simpa only [energy, cost, means, Equiv.trans_apply, Function.comp_apply,
    Equiv.apply_symm_apply, σ] using h

/-- Sum of the squared Euclidean distances to each cluster's own centroid. -/
noncomputable def euclideanEnergy {d : ℕ} (x : Fin d → Fin (groups * size) → ℝ) (p : Layout groups size) : ℝ :=
  ∑ a, energy (x a) p

/-- The sum of the independently attainable one-dimensional minima. -/
noncomputable def coordinateBound {d : ℕ} (x : Fin d → Fin (groups * size) → ℝ) : ℝ :=
  ∑ a, energy (x a ∘ Tuple.sort (x a)) blocks

theorem coordinateBound_le {d : ℕ} (hs : 0 < size) (x : Fin d → Fin (groups * size) → ℝ)
    (p : Layout groups size) : coordinateBound x ≤ euclideanEnergy x p := by
  classical
  apply Finset.sum_le_sum
  intro a _
  let σ := Tuple.sort (x a)
  have h := sorted_blocks_le_cost hs (x a ∘ σ) (Tuple.monotone_sort (x a))
    (p.trans σ.symm) (means (x a) p)
  change energy (x a ∘ σ) blocks ≤ cost (x a) p (means (x a) p)
  simpa only [cost, Equiv.trans_apply, Function.comp_apply, Equiv.apply_symm_apply] using h

theorem optimal_of_attains_bound {d : ℕ} (hs : 0 < size)
    (x : Fin d → Fin (groups * size) → ℝ) (p : Layout groups size)
    (attains : euclideanEnergy x p = coordinateBound x) (q : Layout groups size) :
    euclideanEnergy x p ≤ euclideanEnergy x q := by
  rw [attains]
  exact coordinateBound_le hs x q

end BalancedMeans

#print axioms BalancedMeans.sort_then_block_optimal
#print axioms BalancedMeans.optimal_of_attains_bound
