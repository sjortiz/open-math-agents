import Sampler
import SimultaneousSampling

/-! A single table approximates a fixed binary predicate on all inputs of length n. -/

namespace SimultaneousSampling

open MeasureTheory

/-- Inputs share the same table. The randomness length d may vary independently of n. -/
theorem exists_table (R : List Bool × List Bool → Bool) (n d : ℕ) :
    ∃ table : Fin (36 * (n + 1)) → Fin d → Bool, ∀ x : List Bool, x.length = n →
      |((Finset.univ.filter (fun i => R (x, List.ofFn (table i)) = true)).card : ℚ) /
          (36 * (n + 1) : ℕ) -
        ((Finset.univ.filter (fun r : Fin d → Bool => R (x, List.ofFn r) = true)).card : ℚ) /
          2 ^ d| < 1 / 6 := by
  classical
  let k := 36 * (n + 1)
  let inst : MeasurableSpace (Fin d → Bool) := ⊤
  let discr : DiscreteMeasurableSpace (Fin d → Bool) := ⟨fun _ => trivial⟩
  let μ := Measure.pi (fun _ : Fin k => (PMF.uniformOfFintype (Fin d → Bool)).toMeasure)
  let accepted (x : Fin n → Bool) :=
    Finset.univ.filter (fun r : Fin d → Bool => R (List.ofFn x, List.ofFn r) = true)
  let bad (x : Fin n → Bool) : Set (Fin k → Fin d → Bool) :=
    {ω | 1 / 6 ≤ |((Finset.univ.filter (fun i => ω i ∈ accepted x)).card : ℝ) / k -
      ((accepted x).card : ℝ) / Fintype.card (Fin d → Bool)|}
  have htail (x : Fin n → Bool) :
      μ.real (bad x) ≤ 2 * Real.exp (-(k : ℝ) / 18) :=
    sampler_uniform_row_tail (accepted x) k (by dsimp [k]; omega)
  obtain ⟨table, htable⟩ := exists_avoiding_rows μ n bad htail
  refine ⟨table, ?_⟩
  intro x hx
  subst n
  have h := htable x.get
  change ¬ 1 / 6 ≤ |((Finset.univ.filter (fun i => table i ∈ accepted x.get)).card : ℝ) /
    k - ((accepted x.get).card : ℝ) / Fintype.card (Fin d → Bool)| at h
  simp only [accepted, Finset.mem_filter, Finset.mem_univ, true_and, List.ofFn_get,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    not_le] at h
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast
  simpa [k] using h

#print axioms exists_table

end SimultaneousSampling
