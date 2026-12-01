import UpstreamPolyTime
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! A deterministic polynomial-time evaluator for delimiter-encoded tables of random words. -/

open ComplexityTheory BitstringEncoding PolyTimeSqrtH4Proof

namespace SharedAdvice

abbrev Word := List Bool
abbrev State := Bool × (Word × Word)
abbrev RowTest := Word × Word → Bool

def step (R : RowTest) (x : Word) (s : State) (b : Bool) : State :=
  if s.1 then (false, (s.2.1 ++ [b], s.2.2))
  else if b then (true, s.2) else (false, ([], R (x,s.2.1) :: s.2.2))

def start : State := (false, [], [])
def votes (R : RowTest) (x a : Word) := (a.foldl (step R x) start).2.2
def majority (v : Word) := if decide ((v.filter id).length ≤ (v.filter (!·)).length) then false else true
def evaluator (R : RowTest) (z : Word × Word) := majority (votes R z.1 z.2)

theorem step_time (R : RowTest) (hR : IsPolyTime R) :
    IsPolyTime (fun p : (Word × State) × Bool => step R p.1.1 p.1.2 p.2) := by
  let A := (Word × State) × Bool
  have hx : IsPolyTime (fun p : A => p.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hs : IsPolyTime (fun p : A => p.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have htag := isPolyTime_comp hs isPolyTime_fst
  have hdata := isPolyTime_comp hs isPolyTime_snd
  have hw := isPolyTime_comp hdata isPolyTime_fst
  have hv := isPolyTime_comp hdata isPolyTime_snd
  have hb : IsPolyTime (fun p : A => p.2) := isPolyTime_snd
  have hbit := isPolyTime_comp hb isPolyTime_singleton
  have hrow := isPolyTime_comp (isPolyTime_pair hw hbit) isPolyTime_append
  have hval := isPolyTime_comp (isPolyTime_pair hx hw) hR
  have hlist := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp hval isPolyTime_singleton) hv)
    isPolyTime_append
  exact isPolyTime_ite htag (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair hrow hv))
    (isPolyTime_ite hb (isPolyTime_pair (isPolyTime_const true) hdata)
      (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair (isPolyTime_const []) hlist)))

private theorem word_bits (w : Word) : (bitEncode w).length = 3*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (delimit [b] ++ bitEncode w).length = _
    simp [length_delimit, ih, Nat.mul_add, Nat.add_comm]

private theorem state_bits (s : State) :
    (bitEncode s).length = 6*s.2.1.length + 3*s.2.2.length + 4 := by
  rcases s with ⟨t,w,v⟩
  change (delimit [t] ++ (delimit (bitEncode w) ++ bitEncode v)).length = _
  simp [length_delimit, word_bits]
  omega

private theorem fold_bound (R : RowTest) (x a : Word) (s : State) :
    let s' := a.foldl (step R x) s
    s'.2.1.length + s'.2.2.length ≤ s.2.1.length + s.2.2.length + a.length := by
  induction a generalizing s with
  | nil => simp
  | cons b a ih =>
    have h := ih (step R x s b)
    rcases s with ⟨t,w,v⟩
    cases t <;> cases b <;> simp [step] at h ⊢ <;> omega

theorem evaluator_time (R : RowTest) (hR : IsPolyTime R) : IsPolyTime (evaluator R) := by
  have hfold := isPolyTime_foldlCtx (init := fun _ : Word => start)
    (step := fun p : (Word × State) × Bool => step R p.1.1 p.1.2 p.2)
    (isPolyTime_const _) (step_time R hR) (Polynomial.C 6 * Polynomial.X + 4) (by
      intro x a rest
      have h := fold_bound R x a start
      simp only [start, List.length_nil, Nat.zero_add] at h
      change (bitEncode (a.foldl (step R x) start)).length ≤
        (Polynomial.C 6 * Polynomial.X + 4).eval
          (delimit (bitEncode x) ++ bitEncode (a ++ rest)).length
      simp only [state_bits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_ofNat, List.length_append, length_delimit, word_bits, start]
      omega)
  have hv : IsPolyTime (fun z : Word × Word => votes R z.1 z.2) :=
    isPolyTime_comp (isPolyTime_comp hfold isPolyTime_snd) isPolyTime_snd
  have hn : IsPolyTime (fun b : Bool => !b) := by
    have h := isPolyTime_ite (isPolyTime_id (α := Bool)) (isPolyTime_const false)
      (isPolyTime_const true)
    convert h using 1
    funext b
    cases b <;> rfl
  have hy := isPolyTime_comp (isPolyTime_filter (isPolyTime_id (α := Bool))) isPolyTime_listLength
  have hn' := isPolyTime_comp (isPolyTime_filter hn) isPolyTime_listLength
  change IsPolyTime (fun z : Word × Word => majority (votes R z.1 z.2))
  apply isPolyTime_comp hv
  change IsPolyTime (fun v : Word => if decide ((v.filter id).length ≤ (v.filter (!·)).length) then false else true)
  exact (isPolyTime_ite (isPolyTime_comp (isPolyTime_pair hy hn') isPolyTime_leNat)
    (isPolyTime_const false) (isPolyTime_const true))

def pack (rows : List Word) := rows.flatMap delimit

private theorem read_row (R : RowTest) (x row w v : Word) :
    (delimit row).foldl (step R x) (false,w,v) = (false,[],R (x,w ++ row) :: v) := by
  induction row generalizing w with
  | nil => simp [delimit, step]
  | cons b row ih =>
    simpa [delimit, step, List.append_assoc] using ih (w ++ [b])

private theorem read_rows (R : RowTest) (x : Word) (rows : List Word) (v : Word) :
    (pack rows).foldl (step R x) (false,[],v) =
      (false,[],(rows.map fun r => R (x,r)).reverse ++ v) := by
  induction rows generalizing v with
  | nil => rfl
  | cons r rs ih =>
    simp [pack, List.foldl_append, read_row] at *
    rw [ih]

theorem votes_pack (R : RowTest) (x : Word) (rows : List Word) :
    votes R x (pack rows) = (rows.map fun r => R (x,r)).reverse := by
  simp [votes, start, read_rows]

theorem pack_length {d : ℕ} (rows : List Word) (h : ∀ w ∈ rows, w.length = d) :
    (pack rows).length = rows.length * (2*d+1) := by
  induction rows with
  | nil => simp [pack]
  | cons r rs ih =>
    have hr := h r (by simp)
    have hrest := ih (fun w hw => h w (by simp [hw]))
    simp [pack, length_delimit, hr, Nat.succ_mul] at *
    omega

private theorem true_count {k : ℕ} (f : Fin k → Bool) :
    ((List.ofFn f).filter id).length = (Finset.univ.filter fun i => f i = true).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, Fin.card_filter_univ_succ]
    cases f 0 <;> simp [ih]

def tableAdvice {k d : ℕ} (table : Fin k → Fin d → Bool) : Word :=
  pack (List.ofFn fun i => List.ofFn (table i))

theorem tableAdvice_length {k d : ℕ} (table : Fin k → Fin d → Bool) :
    (tableAdvice table).length = k*(2*d+1) := by
  unfold tableAdvice
  rw [pack_length (d := d)]
  · simp
  · simp

theorem evaluator_table (R : RowTest) (x : Word) {k d : ℕ}
    (table : Fin k → Fin d → Bool) :
    evaluator R (x,tableAdvice table) =
      decide (k < 2 * (Finset.univ.filter fun i => R (x,List.ofFn (table i)) = true).card) := by
  let f := fun i => R (x,List.ofFn (table i))
  have ht := true_count f
  have hsum := List.length_eq_length_filter_add (l := List.ofFn f) id
  simp only [List.length_ofFn, id_eq] at hsum
  simp only [evaluator, tableAdvice, votes_pack, majority, List.map_ofFn,
    List.filter_reverse, List.length_reverse, Function.comp_def]
  change (if decide (((List.ofFn f).filter id).length ≤ ((List.ofFn f).filter (!·)).length)
    then false else true) = _
  change (if decide (((List.ofFn f).filter id).length ≤ ((List.ofFn f).filter (!·)).length)
    then false else true) = decide (k < 2*(Finset.univ.filter fun i => f i = true).card)
  rw [← ht]
  split <;> rename_i hh <;> simp only [decide_eq_true_eq, not_le] at hh <;>
    symm <;> simp only [decide_eq_false_iff_not, decide_eq_true_eq] <;> omega

theorem polynomial_advice_of_tables {L : DecisionProblem} (p : Polynomial ℕ)
    (R : RowTest) (hR : IsPolyTime R)
    (v : (n : ℕ) → Fin (36*(n+1)) → Fin (p.eval n) → Bool)
    (hv : ∀ x, L x = decide (36*(x.length+1) < 2*(Finset.univ.filter fun i =>
        R (x,List.ofFn (v x.length i)) = true).card)) :
    ∃ (M : Word × Word → Bool) (a : ℕ → Word) (q : Polynomial ℕ), IsPolyTime M ∧
      (∀ n, (a n).length = q.eval n) ∧ ∀ x, M (x,a x.length) = L x := by
  refine ⟨evaluator R, fun n => tableAdvice (v n),
    36*(Polynomial.X+1)*(2*p+1), evaluator_time R hR, ?_, ?_⟩
  · intro n
    simp [tableAdvice_length]
  · intro x
    rw [evaluator_table, hv]

end SharedAdvice
#print axioms SharedAdvice.evaluator_time
#print axioms SharedAdvice.votes_pack
#print axioms SharedAdvice.pack_length

#print axioms SharedAdvice.polynomial_advice_of_tables
