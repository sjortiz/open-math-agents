import SimultaneousTables

/-! Exhaustive deterministic selection of a table for one predicate. -/

namespace SimultaneousSampling

private def tuples {α : Type} (values : List α) : (m : ℕ) → List (Fin m → α)
  | 0 => [Fin.elim0]
  | m + 1 => values.flatMap fun a => (tuples values m).map (Fin.cons a)

private theorem mem_tuples {α : Type} (values : List α) (h : ∀ a, a ∈ values)
    {m : ℕ} (v : Fin m → α) : v ∈ tuples values m := by
  induction m with
  | zero =>
    have eq : v = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [tuples, eq]
  | succ m ih =>
    apply List.mem_flatMap.mpr
    exact ⟨v 0, h _, List.mem_map.mpr ⟨Fin.tail v, ih _, Fin.cons_self_tail v⟩⟩

private theorem length_tuples {α : Type} (values : List α) (m : ℕ) :
    (tuples values m).length = values.length ^ m := by
  induction m with
  | zero => simp [tuples]
  | succ m ih => simp [tuples, List.length_flatMap, ih, pow_succ, Nat.mul_comm]

private def bits (n : ℕ) := tuples [false, true] n

private theorem mem_bits {n : ℕ} (x : Fin n → Bool) : x ∈ bits n :=
  mem_tuples _ (fun b => by cases b <;> simp) x

private def accurate (R : List Bool × List Bool → Bool) (n d : ℕ)
    (t : Fin (36 * (n + 1)) → Fin d → Bool) (x : Fin n → Bool) : Bool :=
  decide (|((Finset.univ.filter (fun i => R (List.ofFn x, List.ofFn (t i)) = true)).card : ℚ) /
    (36 * (n + 1) : ℕ) -
    ((Finset.univ.filter (fun r : Fin d → Bool => R (List.ofFn x, List.ofFn r) = true)).card : ℚ) /
    2 ^ d| < 1 / 6)

/-- The exhaustive search space has one table for each string of d * 36(n+1) bits. -/
theorem search_space_size (n d : ℕ) :
    (tuples (bits d) (36 * (n + 1))).length = 2 ^ (d * (36 * (n + 1))) := by
  simp [bits, length_tuples, pow_mul]

/-- Select the first successful table in an explicit enumeration of binary words and tables. -/
def searchTable (R : List Bool × List Bool → Bool) (n d : ℕ) :
    Fin (36 * (n + 1)) → Fin d → Bool :=
  ((tuples (bits d) (36 * (n + 1))).find? fun t => (bits n).all (accurate R n d t)).getD
    (fun _ _ => false)

/-- The default branch in the table search is unreachable, and the result works on every input. -/
theorem searchTable_correct (R : List Bool × List Bool → Bool) (n d : ℕ)
    (x : List Bool) (hx : x.length = n) :
    |((Finset.univ.filter (fun i => R (x, List.ofFn (searchTable R n d i)) = true)).card : ℚ) /
          (36 * (n + 1) : ℕ) -
        ((Finset.univ.filter (fun r : Fin d → Bool => R (x, List.ofFn r) = true)).card : ℚ) /
          2 ^ d| < 1 / 6 := by
  subst n
  obtain ⟨v, hv⟩ := exists_table R x.length d
  have ok : (bits x.length).all (accurate R x.length d v) := by
    apply List.all_eq_true.mpr
    intro y _
    exact decide_eq_true (hv (List.ofFn y) (by simp))
  let tables := tuples (bits d) (36 * (x.length + 1))
  let test := fun t => (bits x.length).all (accurate R x.length d t)
  have found : (tables.find? test).isSome :=
    List.find?_isSome.mpr ⟨v, mem_tuples _ mem_bits v, ok⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp found
  have hall := List.find?_some ht
  have hy := List.all_eq_true.mp hall x.get (mem_bits x.get)
  have hspec := of_decide_eq_true (show accurate R x.length d t x.get from hy)
  change |((Finset.univ.filter (fun i => R (x, List.ofFn ((tables.find? test).getD
      (fun _ _ => false) i)) = true)).card : ℚ) / _ - _| < 1 / 6
  rw [ht]
  simpa only [List.ofFn_get, Option.getD_some] using hspec

/-- Read an indexed row, using the same unary-length input convention as the registered generator. -/
def exhaustiveRow (R : List Bool × List Bool → Bool) (width : ℕ → ℕ)
    (z : List Bool × ℕ) : List Bool :=
  if h : z.2 < 36 * (z.1.length + 1) then
    List.ofFn (searchTable R z.1.length (width z.1.length) ⟨z.2, h⟩)
  else []

private theorem exhaustiveRow_in_range (R : List Bool × List Bool → Bool) (width : ℕ → ℕ)
    (s : List Bool) {n : ℕ} (hlen : s.length = n) (i : Fin (36 * (n + 1))) :
    exhaustiveRow R width (s, i.val) = List.ofFn (searchTable R n (width n) i) := by
  subst n
  simp [exhaustiveRow, i.isLt]

/-- This generator satisfies the registered length, sample-size and error conditions. -/
theorem exhaustiveRow_spec (R : List Bool × List Bool → Bool) (p : Polynomial ℕ)
    (x : List Bool) :
    let q : Polynomial ℕ := 36 * (Polynomial.X + 1)
    let G := exhaustiveRow R (fun n => p.eval n)
    0 < q.eval x.length ∧
      (∀ i < q.eval x.length, (G (List.replicate x.length false, i)).length = p.eval x.length) ∧
      |(((Finset.range (q.eval x.length)).filter (fun i =>
          R (x, G (List.replicate x.length false, i)) = true)).card : ℚ) / (q.eval x.length : ℕ) -
        ((Finset.univ.filter (fun r : Fin (p.eval x.length) → Bool =>
          R (x, List.ofFn r) = true)).card : ℚ) / 2 ^ (p.eval x.length)| < 1 / 6 := by
  dsimp only
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  refine ⟨by positivity, ?_, ?_⟩
  · intro i hi
    simp [exhaustiveRow, hi]
  · let k := 36 * (x.length + 1)
    let G := exhaustiveRow R (fun n => p.eval n)
    let test (i : ℕ) := R (x, G (List.replicate x.length false, i)) = true
    have count : ((Finset.range k).filter test).card =
        (Finset.univ.filter (fun i : Fin k =>
          R (x, List.ofFn (searchTable R x.length (p.eval x.length) i)) = true)).card := by
      rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, Finset.filter_map, Finset.card_map]
      congr 1
      apply Finset.filter_congr
      intro i _
      change (R (x, exhaustiveRow R _ (List.replicate x.length false, i.val)) = true) ↔ _
      rw [exhaustiveRow_in_range R (fun n => p.eval n) _ (List.length_replicate ..) i]
    rw [show ((Finset.range k).filter test).card = _ from count]
    exact searchTable_correct R x.length (p.eval x.length) x rfl

#print axioms search_space_size
#print axioms exhaustiveRow_spec
#print axioms searchTable_correct

end SimultaneousSampling
