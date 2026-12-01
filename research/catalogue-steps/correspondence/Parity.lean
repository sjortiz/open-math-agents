import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2

/-! The extra coordinate of the catalogue word is the parity of its 111 point coordinates. -/

namespace PlaneTen

open Finset

abbrev tailWord (I : Fin 111 → Fin 111 → Bool) (a : Fin 111 → ZMod 2) :
    Fin 111 → ZMod 2 :=
  fun p => ∑ l, a l * (if I l p = true then 1 else 0)

abbrev extendedWord (I : Fin 111 → Fin 111 → Bool) (a : Fin 111 → ZMod 2) :
    Fin 112 → ZMod 2 :=
  Fin.cons (∑ l, a l) (tailWord I a)

theorem tailParity (I : Fin 111 → Fin 111 → Bool)
    (rows : ∀ l, (univ.filter fun p => I l p = true).card = 11)
    (a : Fin 111 → ZMod 2) :
    (∑ p, tailWord I a p) = ∑ l, a l := by
  simp only [tailWord]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  have hrow : (∑ p : Fin 111, (if I l p = true then (1 : ZMod 2) else 0)) = 1 := by
    rw [← Finset.sum_filter]
    simpa [rows] using (show (11 : ZMod 2) = 1 by decide)
  rw [← Finset.mul_sum, hrow, mul_one]

theorem compareSums (I : Fin 111 → Fin 111 → Bool)
    (rows : ∀ l, (univ.filter fun p => I l p = true).card = 11)
    (a b c : Fin 111 → ZMod 2) :
    extendedWord I a = extendedWord I b + extendedWord I c ↔
    tailWord I a = tailWord I b + tailWord I c := by
  constructor
  · intro h
    ext p
    simpa using congrFun h p.succ
  · intro h
    funext p
    refine Fin.cases ?_ (fun q => ?_) p
    · change (∑ l, a l) = (∑ l, b l) + ∑ l, c l
      rw [← tailParity I rows a, ← tailParity I rows b, ← tailParity I rows c, h]
      exact Finset.sum_add_distrib
    · simpa using congrFun h q

theorem registered_primitive_iff_tail :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2.H4 ↔
    ∀ I : Fin 111 → Fin 111 → Bool,
      (∀ l, (univ.filter fun p => I l p = true).card = 11) →
      (∀ p, (univ.filter fun l => I l p = true).card = 11) →
      (∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true) →
      (∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true) →
      ¬ ∃ a, hammingNorm (tailWord I a) = 19 ∧
        ∀ b c, hammingNorm (tailWord I b) < 19 → hammingNorm (tailWord I c) < 19 →
          tailWord I a ≠ tailWord I b + tailWord I c := by
  constructor
  · intro h I rows cols rowPairs colPairs ⟨a, ha, primitive⟩
    have ex : ∃ a, hammingNorm (tailWord I a) = 19 ∧
        ∀ b c, hammingNorm (tailWord I b) < 19 → hammingNorm (tailWord I c) < 19 →
          extendedWord I a ≠ extendedWord I b + extendedWord I c := by
      exact ⟨a, ha, fun b c hb hc he => primitive b c hb hc ((compareSums I rows a b c).mp he)⟩
    exact h I rows cols rowPairs colPairs ex
  · intro h I rows cols rowPairs colPairs
    change (¬ ∃ a, hammingNorm (tailWord I a) = 19 ∧
      ∀ b c, hammingNorm (tailWord I b) < 19 → hammingNorm (tailWord I c) < 19 →
        extendedWord I a ≠ extendedWord I b + extendedWord I c)
    intro ⟨a, ha, primitive⟩
    exact h I rows cols rowPairs colPairs
      ⟨a, ha, fun b c hb hc he => primitive b c hb hc ((compareSums I rows a b c).mpr he)⟩

#print axioms registered_primitive_iff_tail

end PlaneTen
