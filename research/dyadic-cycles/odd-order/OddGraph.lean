import OddOrder.FeitThompson
import Geometry
import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-! Odd-order regular matching consequences of the catalogue geometry and Feit–Thompson. -/

open SimpleGraph

/-- The catalogue geometry theorem gives the stated quantitative bound for
arbitrary regular matchings of finite odd-order groups. -/
theorem oddRegularMatching {A : Type} [Group A] [Finite A]
    (oddA : Odd (Nat.card A)) (a b : A) (a1 : a ≠ 1) (b1 : b ≠ 1) (ab : a ≠ b)
    (gen : Subgroup.closure ({a,b} : Set A) = ⊤) :
    ∃ k : ℕ, 2 ≤ k ∧ 25^k ≤ 625*(Nat.card A)^4 ∧ cycleGraph (2^k) ⊑
      SimpleGraph.fromRel (fun u v : Bool × A => u.1=false ∧ v.1=true ∧
        (v.2=u.2 ∨ v.2=a*u.2 ∨ v.2=b*u.2)) := by
  let _ := OddOrder.feitThompson oddA
  exact OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R2.solvable_bound
    OMA.solution oddA a b a1 b1 ab gen

theorem oddRegularParent :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1.H2 := by
  intro A _ _ a b gen a1 b1 ab odd _
  obtain ⟨k,lo,_,cycle⟩ := oddRegularMatching odd a b a1 b1 ab gen
  exact ⟨k,lo,cycle⟩

theorem oddRegularSibling :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro A _ _ a b gen a1 b1 ab _ _ odd _ _
  obtain ⟨k,lo,_,cycle⟩ := oddRegularMatching odd a b a1 b1 ab gen
  exact ⟨k,lo,cycle⟩

#print axioms oddRegularMatching
#print axioms oddRegularParent
#print axioms oddRegularSibling
