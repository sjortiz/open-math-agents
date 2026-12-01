import Advice
import SamplerSearch

/-! Adleman's polynomial advice theorem in the catalogue's machine model. -/

namespace SimultaneousSampling

open ComplexityTheory

theorem bool_majority_of_frequency {d k : ℕ} (hk : 0 < k) (b : Bool)
    (test : (Fin d → Bool) → Bool) (v : Fin k → Fin d → Bool)
    (hcorrect : (2 : ℚ)/3 ≤ ((Finset.univ.filter fun r => test r = b).card : ℚ) / 2^d)
    (hclose : |((Finset.univ.filter fun i => test (v i) = true).card : ℚ) / k -
      ((Finset.univ.filter fun r => test r = true).card : ℚ) / 2^d| < 1/6) :
    b = decide (k < 2 * (Finset.univ.filter fun i => test (v i) = true).card) := by
  let c := (Finset.univ.filter fun i => test (v i) = true).card
  let t := (Finset.univ.filter fun r => test r = true).card
  let f := (Finset.univ.filter fun r => test r = false).card
  change b = decide (k < 2*c)
  change |(c : ℚ)/k - (t : ℚ)/2^d| < 1/6 at hclose
  have bounds := abs_lt.mp hclose
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  cases b
  · change (2 : ℚ)/3 ≤ (f : ℚ)/2^d at hcorrect
    have hsum : t + f = 2^d := by
      dsimp [t,f]
      simp only [Bool.eq_false_iff]
      rw [Finset.card_filter_add_card_filter_not]
      simp
    have hsum' : (t : ℚ)/2^d + (f : ℚ)/2^d = 1 := by
      rw [← add_div, ← Nat.cast_add, hsum]
      push_cast
      exact div_self (by positivity)
    have h := (div_lt_iff₀ hk').mp (show (c : ℚ)/k < 1/2 by linarith)
    have h' : 2 * c ≤ k := by exact_mod_cast (show 2*(c : ℚ) ≤ k by linarith)
    simp [Nat.not_lt.mpr h']
  · change (2 : ℚ)/3 ≤ (t : ℚ)/2^d at hcorrect
    have h := (lt_div_iff₀ hk').mp (show (1 : ℚ)/2 < (c : ℚ)/k by linarith)
    have h' : k < 2*c := by exact_mod_cast (show (k : ℚ) < 2*c by linarith)
    simp [h']

/-- One deterministic machine evaluates each input with polynomially many advice bits
shared by all inputs of the same length. -/
theorem bpp_polynomial_advice {L : DecisionProblem} (hL : L ∈ BPP) :
    ∃ (M : List Bool × List Bool → Bool) (a : ℕ → List Bool) (q : Polynomial ℕ),
      IsPolyTime M ∧ (∀ n, (a n).length = q.eval n) ∧ ∀ x, M (x, a x.length) = L x := by
  obtain ⟨p, R, hR, hcorrect⟩ := hL
  let v := fun n => searchTable R n (p.eval n)
  apply SharedAdvice.polynomial_advice_of_tables p R hR v
  intro x
  exact bool_majority_of_frequency (by omega) (L x) (fun r => R (x, List.ofFn r))
    (v x.length) (hcorrect x) (searchTable_correct R x.length (p.eval x.length) x rfl)

#print axioms bpp_polynomial_advice

end SimultaneousSampling
