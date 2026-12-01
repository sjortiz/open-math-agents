import Residual

/-! Exhaustive finite exponent ranges with no bound on the odd factors. -/

open UnitaryResidual

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem scan_core625_to24 :
    ∀ a : Fin 25, passes a.val 625 = decide (a.val = 18) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem scan_core42255027_to24 :
    ∀ a : Fin 25, passes a.val (3 ^ 7 * 139 ^ 2) = false := by
  decide +kernel

theorem test_core625_to24 {a : ℕ} (ha : a ≤ 24) :
    registeredTest a 625 ↔ a = 18 := by
  rw [← passes_iff (by decide : 0 < 625)]
  exact (congrArg (· = true) (scan_core625_to24 ⟨a, by omega⟩)).to_iff.trans decide_eq_true_iff

theorem no_test_core42255027_to24 {a : ℕ} (ha : a ≤ 24) :
    ¬ registeredTest a (3 ^ 7 * 139 ^ 2) := by
  rw [← passes_iff (by decide : 0 < 3 ^ 7 * 139 ^ 2), scan_core42255027_to24 ⟨a, by omega⟩]
  decide

#print axioms test_core625_to24
#print axioms no_test_core42255027_to24
