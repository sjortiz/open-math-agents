import Geometry

/-! Odd-order regular matching consequences of the catalogue geometry for solvable groups. -/

open SimpleGraph

/-- The catalogue geometry theorem gives the stated quantitative bound for
arbitrary regular matchings of finite odd-order groups. -/
theorem solvableMatching {A : Type} [Group A] [Finite A] [Group.IsSolvable A]
    (oddA : Odd (Nat.card A)) (a b : A) (a1 : a ≠ 1) (b1 : b ≠ 1) (ab : a ≠ b)
    (gen : Subgroup.closure ({a,b} : Set A) = ⊤) :
    ∃ k : ℕ, 2 ≤ k ∧ 25^k ≤ 625*(Nat.card A)^4 ∧ cycleGraph (2^k) ⊑
      SimpleGraph.fromRel (fun u v : Bool × A => u.1=false ∧ v.1=true ∧
        (v.2=u.2 ∨ v.2=a*u.2 ∨ v.2=b*u.2)) := by
  exact OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R2.solvable_bound
    OMA.solution oddA a b a1 b1 ab gen

#print axioms solvableMatching
