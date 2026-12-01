import CubicVerifierMachine

/-! Enumerating the vertices from a unary input field in polynomial time. -/
namespace CubicVerifierRange

open ComplexityTheory BitstringEncoding PolyTimeSqrtH4Proof
open CubicVerifierMachine CubicColorCertificate PNPResearch.SubsetSumCertificates

private def extend (xs : List ℕ) (_ : Bool) := xs ++ [xs.length]

private theorem fold_range (w : List Bool) (n : ℕ) :
    w.foldl extend (List.range n) = List.range (n+w.length) := by
  induction w generalizing n with
  | nil => simp
  | cons b w ih =>
    simp only [List.foldl_cons, extend, List.length_range, ← List.range_succ, ih,
      List.length_cons]
    congr 1
    omega

private theorem range_bound (n : ℕ) : (bitEncode (List.range n)).length ≤ n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsize : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self)
    rw [List.range_succ, bitEncode_append, List.length_append, bitEncode_singleton,
      length_delimit, nat_bitEncode_length]
    nlinarith

/-- A unary clock can produce the list of its positions. The intermediate
encoded ranges have length at most the square of the consumed prefix length. -/
theorem range_length_time : IsPolyTime (fun w : List Bool => List.range w.length) := by
  have hacc : IsPolyTime (fun p : (Bool × List ℕ) × Bool => p.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hs : IsPolyTime (fun p : (Bool × List ℕ) × Bool => extend p.1.2 p.2) :=
    isPolyTime_comp (isPolyTime_pair hacc
      (isPolyTime_comp (isPolyTime_comp hacc isPolyTime_listLength) isPolyTime_singleton))
      isPolyTime_append
  have hf : IsPolyTime (fun p : Bool × List Bool => p.2.foldl extend []) := by
    apply isPolyTime_foldlCtx (init := fun _ : Bool => ([] : List ℕ))
      (step := fun p : (Bool × List ℕ) × Bool => extend p.1.2 p.2)
      (isPolyTime_const _) hs (Polynomial.X * Polynomial.X)
    intro a done rem
    change (bitEncode (done.foldl extend (List.range 0))).length ≤ _
    rw [fold_range, Nat.zero_add]
    apply (range_bound _).trans
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    apply Nat.mul_le_mul <;>
      simp [bitEncode_pair, length_delimit, bitEncode_bool,
        PNPResearch.RawDelimiterParser.boolList_encode_length] <;> omega
  have h := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (α := List Bool) false) isPolyTime_id) hf
  have he (w : List Bool) : w.foldl extend [] = List.range w.length := by
    simpa using fold_range w 0
  simpa only [id_eq, he] using h

theorem vertices_time :
    IsPolyTime (fun word : List Bool => List.range (CubicColorCertificate.order word)) := by
  have h := isPolyTime_comp
    (isPolyTime_comp (isPolyTime_comp fields_time isPolyTime_snd) isPolyTime_fst)
    range_length_time
  simpa only [(fields_spec _).2.1] using h

#print axioms vertices_time
end CubicVerifierRange
