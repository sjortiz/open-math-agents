import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R2
import OddOrder.FeitThompson

/-! The finite odd-order solvability theorem is due to Feit and Thompson.
Lean formalization by Yawara Ishida and the contributors to yawara/odd-order. -/

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R2.H2 := by
  intro S _ _ _ hodd
  exact IsSimpleGroup.comm_iff_isSolvable.mpr (OddOrder.feitThompson hodd)

#print axioms OddOrder.feitThompson
#print axioms OMA.solution
