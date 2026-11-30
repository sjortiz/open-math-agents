import BalancedMeans

/-! Exact integer verification of the squared-error objective for binary triples. -/

namespace BinaryTripleObjective

open BalancedMeans
open scoped BigOperators

private def bitValue (b : Bool) : ℝ := if b then 1 else 0

/-- The real observations associated to an arbitrary binary data matrix. -/
def realPoints {k d : ℕ} (data : Fin d → Fin (k * 3) → Bool) :
    Fin d → Fin (k * 3) → ℝ := fun a j => bitValue (data a j)

/-- A coordinate of a triple contributes precisely when its bits differ. -/
def mixed (a b c : Bool) : Bool := (a != b) || (a != c)

/-- Number of disagreeing pairs among the three unordered pairs of slots. -/
def disagreements (a b c : Bool) : ℕ :=
  (if a != b then 1 else 0) +
  (if a != c then 1 else 0) +
  (if b != c then 1 else 0)

theorem disagreements_eq (a b c : Bool) :
    disagreements a b c = if mixed a b c then 2 else 0 := by
  cases a <;> cases b <;> cases c <;> decide

/-- Count mixed coordinates across every triple in the supplied partition. -/
def mixedCount {k d : ℕ} (data : Fin d → Fin (k * 3) → Bool)
    (p : Layout k 3) : ℕ :=
  ∑ a, ∑ i, if mixed (data a (p (i, 0))) (data a (p (i, 1)))
    (data a (p (i, 2))) then 1 else 0

private theorem bit_cost (a b c : Bool) :
    let mean := (bitValue a + bitValue b + bitValue c) / 3
    3 * ((bitValue a - mean)^2 + (bitValue b - mean)^2 + (bitValue c - mean)^2) =
      2 * (if mixed a b c then (1 : ℝ) else 0) := by
  cases a <;> cases b <;> cases c <;> norm_num [bitValue, mixed]

/-- For arbitrary binary data and any triple layout, three times the centroid
objective equals twice the number of mixed cluster-coordinate pairs. -/
theorem scaled_energy_eq {k d : ℕ} (data : Fin d → Fin (k * 3) → Bool)
    (p : Layout k 3) :
    3 * euclideanEnergy (realPoints data) p = 2 * (mixedCount data p : ℝ) := by
  simp only [euclideanEnergy, energy, cost, mixedCount, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Fin.sum_univ_three, means, Nat.cast_ofNat, realPoints, mul_add] using
    bit_cost (data a (p (i, 0))) (data a (p (i, 1))) (data a (p (i, 2)))

/-- Sum the disagreeing unordered pairs of slots over every coordinate. -/
def pairCount {k d : ℕ} (data : Fin d → Fin (k * 3) → Bool)
    (p : Layout k 3) : ℕ :=
  ∑ a, ∑ i, disagreements (data a (p (i, 0))) (data a (p (i, 1))) (data a (p (i, 2)))

theorem pairCount_eq {k d : ℕ} (data : Fin d → Fin (k * 3) → Bool)
    (p : Layout k 3) : pairCount data p = 2 * mixedCount data p := by
  simp only [pairCount, mixedCount, Finset.mul_sum, disagreements_eq]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  split <;> decide

/-- The total unordered disagreement count equals three times the centroid SSE. -/
theorem scaled_energy_eq_pairCount {k d : ℕ} (data : Fin d → Fin (k * 3) → Bool)
    (p : Layout k 3) :
    3 * euclideanEnergy (realPoints data) p = (pairCount data p : ℝ) := by
  rw [scaled_energy_eq, pairCount_eq, Nat.cast_mul, Nat.cast_ofNat]

/-- Division-free comparison with the rational threshold numerator/denominator.
Zero denominators are rejected. -/
def checkThreshold {k d : ℕ} (data : Fin d → Fin (k * 3) → Bool)
    (p : Layout k 3) (numerator : ℤ) (denominator : ℕ) : Bool :=
  decide (0 < denominator ∧
    (2 : ℤ) * denominator * (mixedCount data p : ℤ) ≤ 3 * numerator)

theorem checkThreshold_correct {k d : ℕ} (data : Fin d → Fin (k * 3) → Bool)
    (p : Layout k 3) (numerator : ℤ) (denominator : ℕ) (h : 0 < denominator) :
    checkThreshold data p numerator denominator = true ↔
      euclideanEnergy (realPoints data) p ≤ (numerator : ℝ) / denominator := by
  simp only [checkThreshold, decide_eq_true_eq, h, true_and]
  have hd : (0 : ℝ) < denominator := by exact_mod_cast h
  rw [le_div_iff₀ hd]
  have hs := scaled_energy_eq data p
  have he : euclideanEnergy (realPoints data) p * denominator =
      (2 * (denominator : ℝ) * (mixedCount data p : ℝ)) / 3 := by
    linarith [congrArg (fun x : ℝ => x * denominator) hs]
  rw [he, div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  rw [mul_comm (numerator : ℝ) 3]
  exact_mod_cast Iff.rfl

#print axioms disagreements_eq
#print axioms scaled_energy_eq
#print axioms scaled_energy_eq_pairCount
#print axioms checkThreshold_correct

end BinaryTripleObjective
