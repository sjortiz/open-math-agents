import FormalConjectures.Wikipedia.BergeFulkersonConjecture
import FormalConjecturesForMathlib.Computability.Complexity
import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-! A concrete language of non-three-edge-colorable labeled cubic graphs. -/

namespace CubicProofLanguage

open SimpleGraph BergeFulkersonConjecture

/-- A unary vertex count, a zero delimiter, then the row-major adjacency matrix. -/
def encode {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List Bool :=
  List.replicate n true ++ false :: List.ofFn (fun k : Fin (n * n) =>
    let ij := finProdFinEquiv.symm k
    decide (G.Adj ij.1 ij.2))

theorem encode_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (encode G).length = n + (n * n + 1) := by
  simp [encode]

theorem vertex_count_eq_of_encode_eq {n m : ℕ} (G : SimpleGraph (Fin n))
    (H : SimpleGraph (Fin m)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : encode G = encode H) : n = m := by
  have hsize := congrArg List.length h
  rw [encode_length, encode_length] at hsize
  rcases lt_trichotomy n m with h | h | h
  · have hmul := Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt h)
    omega
  · exact h
  · have hmul := Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt h)
    omega

theorem graph_eq_of_encode_eq {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : encode G = encode H) : G = H := by
  have hbits := (List.cons.inj (List.append_cancel_left h)).2
  have htable := List.ofFn_injective hbits
  ext i j
  have entry := congrFun htable (finProdFinEquiv (i, j))
  simpa using entry

/-- A word is valid if it encodes a simple cubic graph, and is accepted
exactly when that graph does not have a proper three-edge coloring. -/
def Accepts (word : List Bool) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (adjDec : DecidableRel G.Adj),
    letI := adjDec
    encode G = word ∧ IsCubic G ∧ ¬ G.lineGraph.Colorable 3

/-- The Boolean language corresponding to the concrete acceptance predicate.
This uses classical decidability to package a language, with no running-time
claim about deciding membership. -/
noncomputable def language : ComplexityTheory.DecisionProblem :=
  fun word => @decide (Accepts word) (Classical.propDecidable _)

theorem language_spec (word : List Bool) : language word = true ↔ Accepts word := by
  exact Iff.of_eq (@decide_eq_true_eq (Accepts word) (Classical.propDecidable _))

theorem accepts_encode_iff {n : ℕ} (G : SimpleGraph (Fin n)) [adjG : DecidableRel G.Adj] :
    Accepts (encode G) ↔ IsCubic G ∧ ¬ G.lineGraph.Colorable 3 := by
  constructor
  · rintro ⟨m, H, adjDec, heq, hCubic, hColor⟩
    have hn := @vertex_count_eq_of_encode_eq m n H G adjDec adjG heq
    subst m
    have hG := @graph_eq_of_encode_eq n H G adjDec adjG heq
    subst H
    have sameDec : adjDec = adjG := Subsingleton.elim _ _
    cases sameDec
    exact ⟨hCubic, hColor⟩
  · rintro ⟨hCubic, hColor⟩
    exact ⟨n, G, inferInstance, rfl, hCubic, hColor⟩

end CubicProofLanguage
