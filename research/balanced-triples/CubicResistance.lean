import Mathlib.Tactic

/-! Counting steps for extracting a partial edge coloring from a triple partition.
The classification of actual graph fragments and the executable two-way maps are
in cubic_resistance.py. -/
namespace CubicResistance

/-- A column that has any defective slot cannot also supply its internal
triangle; its other slots belong to true element triangles. A tail forces
two defective slots in the same column, earning the three-unit saving. -/
theorem discarded_column_bound {defective good : ℕ}
    (hasDefect : 0 < defective) (slots : defective + good = 3) :
    good + (if defective ≥ 2 then 3 else 0) ≤ 2 * defective := by
  split_ifs <;> omega

/-- The global count after summing the per-column inequalities. -/
theorem deleted_le_missing {sourceEdges kept discarded broken badSlots badGroups
    stars tails missing : ℕ}
    (goodElementSlots : 3 * kept + discarded + broken = 3 * sourceEdges)
    (badVertices : badSlots + 2 * broken = 3 * badGroups)
    (columnSavings : discarded + 3 * tails ≤ 2 * badSlots)
    (starRows : stars ≤ broken)
    (groupCharges : 2 * badGroups ≤ missing + stars + tails) :
    sourceEdges - kept ≤ missing := by omega

#print axioms discarded_column_bound
#print axioms deleted_le_missing
end CubicResistance
