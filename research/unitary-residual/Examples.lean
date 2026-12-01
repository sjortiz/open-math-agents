import Residual

/-! Kernel-checked sample evaluations of the same residual algorithm. -/

open UnitaryResidual

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem complete_87360 : complete (unitaryNumerator (2 ^ 6)) (2 * 2 ^ 6) =
    some ({3, 5, 7, 13} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem accepts_known_fifth : passes 18 625 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem rejects_17_625 : passes 17 625 = false := by
  decide +kernel

#print axioms complete_87360
#print axioms accepts_known_fifth
#print axioms rejects_17_625
