import CubicColorCertificate
import VerifierEncodingFacts

/-! # Polynomial-time framing and size checks for the cubic graph verifier -/

namespace CubicVerifierMachine

open ComplexityTheory BitstringEncoding PolyTimeSqrtH4Proof CubicColorCertificate
open PNPResearch.RawDelimiterParser (boolList_encode_length)

abbrev Word := List Bool

/-- Delimiter seen, unary order field, adjacency payload. -/
abbrev Fields := Bool × Word × Word

private def step (s : Fields) (b : Bool) : Fields :=
  if s.1 then (true, s.2.1, s.2.2 ++ [b])
  else if b then (false, s.2.1 ++ [true], s.2.2)
  else (true, s.2)

def fields (word : Word) : Fields := word.foldl step (false, [], [])

private theorem weight (w : Word) (s : Fields) :
    (w.foldl step s).2.1.length + (w.foldl step s).2.2.length ≤
      s.2.1.length + s.2.2.length + w.length := by
  induction w generalizing s with
  | nil => simp
  | cons b w ih =>
    have h := ih (step s b)
    rcases s with ⟨d, x, y⟩
    cases d <;> cases b <;> simp [step] at h ⊢ <;> omega

private theorem step_time : IsPolyTime (fun p : Fields × Bool => step p.1 p.2) := by
  have hs : IsPolyTime (fun p : Fields × Bool => p.1) := isPolyTime_fst
  have hb : IsPolyTime (fun p : Fields × Bool => p.2) := isPolyTime_snd
  have hpair := isPolyTime_comp hs isPolyTime_snd
  have hn := isPolyTime_comp hpair isPolyTime_fst
  have hm := isPolyTime_comp hpair isPolyTime_snd
  have hpush := isPolyTime_comp (isPolyTime_pair hm (isPolyTime_comp hb isPolyTime_singleton))
    isPolyTime_append
  have hnext := isPolyTime_comp (isPolyTime_pair hn (isPolyTime_const [true])) isPolyTime_append
  exact isPolyTime_ite (isPolyTime_comp hs isPolyTime_fst)
    (isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair hn hpush))
    (isPolyTime_ite hb (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair hnext hm))
      (isPolyTime_pair (isPolyTime_const true) hpair))

theorem fields_time : IsPolyTime fields := by
  have hs : IsPolyTime (fun p : (Bool × Fields) × Bool => step p.1.2 p.2) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      step_time
  have hf : IsPolyTime (fun p : Bool × Word => fields p.2) := by
    refine isPolyTime_foldlCtx (init := fun _ : Bool => ((false, [], []) : Fields))
      (step := fun p : (Bool × Fields) × Bool => step p.1.2 p.2) (isPolyTime_const _) hs
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) ?_
    intro a done rem
    change (bitEncode (fields done)).length ≤ _
    have h := weight done (false, [], [])
    change (fields done).2.1.length + (fields done).2.2.length ≤ 0 + 0 + done.length at h
    have henc (s : Fields) : (bitEncode s).length = 4 + 6*s.2.1.length + 3*s.2.2.length := by
      rcases s with ⟨d,x,y⟩
      simp [bitEncode_pair, length_delimit, bitEncode_bool, boolList_encode_length]
      omega
    simp only [henc, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      bitEncode_pair, List.length_append, length_delimit, bitEncode_bool, List.length_singleton,
      boolList_encode_length]
    omega
  simpa only [id_eq] using isPolyTime_comp
    (isPolyTime_pair (isPolyTime_const (α := Word) false) isPolyTime_id) hf

private theorem count_ones (n : Nat) (pref : Word) :
    (List.replicate n true).foldl step (false, pref, []) =
      (false, pref ++ List.replicate n true, []) := by
  induction n generalizing pref with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, step, ih, List.append_assoc]

private theorem copy_payload (bits pref acc : Word) :
    bits.foldl step (true, pref, acc) = (true, pref, acc ++ bits) := by
  induction bits generalizing acc with
  | nil => simp
  | cons b bits ih => simp [step, ih, List.append_assoc]

private theorem forms (word : Word) :
    (∃ n, word = List.replicate n true) ∨
      ∃ n payload, word = List.replicate n true ++ false :: payload := by
  induction word with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b rest ih =>
    cases b with
    | false => exact Or.inr ⟨0,rest,rfl⟩
    | true =>
      rcases ih with ⟨n,rfl⟩ | ⟨n,p,rfl⟩
      · exact Or.inl ⟨n+1, by simp [List.replicate_succ]⟩
      · exact Or.inr ⟨n+1,p, by simp [List.replicate_succ]⟩

private theorem order_forms (n : Nat) (p : Word) :
    order (List.replicate n true) = n ∧ order (List.replicate n true ++ false :: p) = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [List.replicate_succ, order, ih]

/-- On all words, extract the exact header test, vertex count and drop used by validAt. -/
theorem fields_spec (w : Word) :
    (fields w).1 = decide (w.take (order w + 1) = List.replicate (order w) true ++ [false]) ∧
    (fields w).2.1.length = order w ∧ (fields w).2.2 = w.drop (order w + 1) := by
  rcases forms w with ⟨n,rfl⟩ | ⟨n,p,rfl⟩
  · have hn := (order_forms n []).1
    simp [fields, hn, count_ones]
  · have hn := (order_forms n p).2
    simp [fields, hn, List.foldl_append, count_ones, step, copy_payload]
    have hh : (List.replicate n true ++ [false]).length = n + 1 := by simp
    simpa only [List.append_assoc, List.singleton_append] using
      And.intro (List.take_left' (l₂ := p) hh) (List.drop_left' (l₂ := p) hh).symm

theorem order_time : IsPolyTime order := by
  have hn := isPolyTime_comp (isPolyTime_comp (isPolyTime_comp fields_time isPolyTime_snd)
    isPolyTime_fst) isPolyTime_listLength
  convert hn using 1
  funext w
  exact (fields_spec w).2.1.symm

theorem matrix_time : IsPolyTime (fun w : Word => w.drop (order w + 1)) := by
  simpa only [← (fields_spec _).2.2] using
    isPolyTime_comp (isPolyTime_comp fields_time isPolyTime_snd) isPolyTime_snd

theorem delimiter_time : IsPolyTime (fun w : Word =>
    decide (w.take (order w + 1) = List.replicate (order w) true ++ [false])) := by
  simpa only [← (fields_spec _).1] using isPolyTime_comp fields_time isPolyTime_fst

theorem square_time : IsPolyTime (fun w : Word => order w * order w) :=
  isPolyTime_comp (isPolyTime_pair order_time order_time) isPolyTime_mulNat

theorem graph_size_time : IsPolyTime (fun w : Word =>
    decide (w.take (order w + 1) = List.replicate (order w) true ++ [false] ∧
      (w.drop (order w + 1)).length = order w * order w)) := by
  have he := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp matrix_time isPolyTime_listLength)
    square_time) PNPResearch.TypedSubsetSumVerifier.isPolyTime_natEq
  simpa [Bool.beq_eq_decide_eq] using isPolyTime_ite delimiter_time he (isPolyTime_const false)

theorem certificate_size_time : IsPolyTime (fun p : Word × Word =>
    decide (p.2.length = 2 * order p.1 * order p.1)) := by
  have hq := isPolyTime_comp (isPolyTime_fst (β := Word)) square_time
  have htwo := isPolyTime_comp (isPolyTime_pair (isPolyTime_const 2) hq) isPolyTime_mulNat
  have he := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_listLength)
    htwo) PNPResearch.TypedSubsetSumVerifier.isPolyTime_natEq
  simpa [Nat.mul_assoc, Bool.beq_eq_decide_eq] using he

#print axioms fields_time
#print axioms fields_spec
#print axioms order_time
#print axioms matrix_time
#print axioms delimiter_time
#print axioms square_time
#print axioms graph_size_time
#print axioms certificate_size_time

end CubicVerifierMachine
