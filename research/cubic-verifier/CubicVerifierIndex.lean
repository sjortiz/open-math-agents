import PNPResearch.PolyTimePrimitives

/-! # Polynomial-time indexed bit reads for the cubic graph verifier -/

namespace CubicVerifierIndex

open ComplexityTheory PolyTimeSqrtH4Proof BitstringEncoding

private abbrev Cursor := ℕ × Bool

/-- The counter records the number of bits consumed. Exactly the bit at the
requested position replaces the initially false result. -/
private def step (i : ℕ) (s : Cursor) (b : Bool) : Cursor :=
  (s.1 + 1, if s.1 = i then b else s.2)

private theorem run (i : ℕ) (w : List Bool) :
    w.foldl (step i) (0, false) = (w.length, w[i]?.getD false) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, step, List.length_append,
      List.length_singleton, Prod.mk.injEq, true_and]
    rcases lt_trichotomy i w.length with hi | hi | hi
    · simp [List.getElem?_append_left hi, Nat.ne_of_gt hi]
    · subst i
      simp
    · rw [List.getElem?_eq_none (l := w ++ [b]) (by simp; omega),
        List.getElem?_eq_none (l := w) (by omega)]
      simp [Nat.ne_of_lt hi]

private theorem step_time : IsPolyTime (fun p : (ℕ × Cursor) × Bool => step p.1.1 p.1.2 p.2) := by
  have hi : IsPolyTime (fun p : (ℕ × Cursor) × Bool => p.1.1) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hs : IsPolyTime (fun p : (ℕ × Cursor) × Bool => p.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hcounter := isPolyTime_comp hs isPolyTime_fst
  have hkeep := isPolyTime_comp hs isPolyTime_snd
  have hnext := isPolyTime_comp (isPolyTime_pair hcounter (isPolyTime_const 1)) isPolyTime_addNat
  have ha := isPolyTime_comp (isPolyTime_pair hcounter hi) isPolyTime_leNat
  have hb := isPolyTime_comp (isPolyTime_pair hi hcounter) isPolyTime_leNat
  have h := isPolyTime_pair hnext (isPolyTime_ite ha (isPolyTime_ite hb isPolyTime_snd hkeep) hkeep)
  convert h using 1
  funext p
  dsimp [step]
  split_ifs <;> simp_all
  omega

theorem lookup_time : IsPolyTime (fun p : List Bool × ℕ => p.1[p.2]?.getD false) := by
  have hf : IsPolyTime (fun p : ℕ × List Bool => p.2.foldl (step p.1) (0, false)) := by
    refine isPolyTime_foldlCtx (init := fun _ : ℕ => ((0, false) : Cursor))
      (step := fun p : (ℕ × Cursor) × Bool => step p.1.1 p.1.2 p.2)
      (isPolyTime_const _) step_time (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) ?_
    intro i done rem
    change (bitEncode (done.foldl (step i) (0, false))).length ≤ _
    rw [run, bitEncode_pair, List.length_append, length_delimit, bitEncode_bool, List.length_singleton,
      bitEncode_nat_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      bitEncode_pair, List.length_append, length_delimit]
    have hc := encodeNat_length_le_of_lt_two_pow done.length done.length (Nat.lt_two_pow_self)
    have hw := list_length_le_bitEncode_length (done ++ rem)
    simp only [List.length_append] at hw
    omega
  have h := isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst)
    (isPolyTime_comp hf (isPolyTime_snd (α := ℕ) (β := Bool)))
  simpa only [run] using h

#print axioms lookup_time

end CubicVerifierIndex
