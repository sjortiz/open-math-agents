import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1
import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2

/-! The point equations in @avivorly's registered profile give an explicit binary
row-space representation for its point indicator, hence all of @Baelfur's dual checks. -/
namespace PlaneTen.Secants

open Finset
abbrev P := Fin 111
abbrev sec (I : P → P → Bool) (S : Finset P) (l : P) := (S.filter fun p => I l p = true).card
abbrev through (I : P → P → Bool) (S : Finset P) (p : P) (j : ℕ) :=
  (univ.filter fun l => sec I S l = j ∧ I l p = true).card

theorem indicator_eq_three_secants (I : P → P → Bool) (S : Finset P)
    (profile : ∀ p, through I S p 3 + 2 * through I S p 5 = if p ∈ S then 9 else 4) (p : P) :
    (if p ∈ S then (1 : ZMod 2) else 0) =
      ∑ l : P, (if sec I S l = 3 then (1 : ZMod 2) else 0) * (if I l p = true then 1 else 0) := by
  have count : (∑ l : P, (if sec I S l = 3 then (1 : ZMod 2) else 0) *
        (if I l p = true then 1 else 0)) = (through I S p 3 : ZMod 2) := by
    calc
      _ = ∑ l : P, (if sec I S l = 3 ∧ I l p = true then (1 : ZMod 2) else 0) := by
        apply sum_congr rfl
        intro l _
        by_cases h : sec I S l = 3 <;> simp [h]
      _ = _ := by rw [← sum_filter]; simp [through]
  rw [count]
  have he := congrArg (fun x : ℕ => (x : ZMod 2)) (profile p)
  by_cases hp : p ∈ S <;> push_cast at he <;> simp [hp, show (2:ZMod 2)=0 by decide] at he ⊢ <;> simpa only [show (9:ZMod 2)=1 by decide, show (4:ZMod 2)=0 by decide] using he.symm

theorem profile_dual (I : P → P → Bool) (S : Finset P)
    (profile : ∀ p, through I S p 3 + 2 * through I S p 5 = if p ∈ S then 9 else 4)
    (z : P → ZMod 2) (hz : ∀ l, (∑ p, (if I l p = true then (1 : ZMod 2) else 0)*z p) = 0) :
    (∑ p ∈ S, z p) = 0 := by
  calc
    _ = ∑ p : P, (if p ∈ S then (1 : ZMod 2) else 0)*z p := by
      simp [ite_mul]
    _ = ∑ p : P, ∑ l : P, (if sec I S l = 3 then (1 : ZMod 2) else 0) *
          ((if I l p = true then 1 else 0)*z p) := by
      apply sum_congr rfl
      intro p _
      rw [indicator_eq_three_secants I S profile p, sum_mul]
      simp only [mul_assoc]
    _ = 0 := by
      rw [sum_comm]
      simp_rw [← mul_sum, hz, mul_zero]
      simp

theorem registered_exclusions_iff :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1.H2 ↔
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2.H2 := by
  constructor
  · intro no I rows cols rp cp
    dsimp only
    rintro ⟨S,hs,_⟩
    exact no I rows cols rp cp ⟨S,hs⟩
  · intro no I rows cols rp cp
    dsimp only
    rintro ⟨S,hs⟩
    exact no I rows cols rp cp ⟨S,hs,profile_dual I S hs.2.2.2⟩

#print axioms registered_exclusions_iff
end PlaneTen.Secants
