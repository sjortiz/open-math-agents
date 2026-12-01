import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1
import Mathlib.Tactic

/-! Constant randomness is derandomized by a finite lookup table of all random strings. -/

namespace ConstantRandomness

open ComplexityTheory

open Turing BitstringEncoding
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono)

private abbrev Buffer (b : ℕ) := {s : List Bool // s.length ≤ b}

private theorem buffer_finite (b : ℕ) : Finite (Buffer b) := by
  let view (s : Buffer b) (i : Fin b) := s.val[i.val]?
  apply Finite.of_injective view
  intro x y h
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < b
  · exact congrFun h ⟨i, hi⟩
  · rw [List.getElem?_eq_none (by omega : x.val.length ≤ i),
      List.getElem?_eq_none (by omega : y.val.length ≤ i)]

private def advance {b : ℕ} (s : Option (Buffer b)) (bit : Bool) :
    Option (Buffer b) :=
  s.bind fun s => if h : (bit :: s.val).length ≤ b then some ⟨bit :: s.val, h⟩ else none

private theorem fold_buffer {b : ℕ} (bits acc : List Bool)
    (h : (bits.reverse ++ acc).length ≤ b) :
    bits.foldl advance (some (⟨acc, by simp only [List.length_append, List.length_reverse] at h; omega⟩ : Buffer b)) =
      some ⟨bits.reverse ++ acc, h⟩ := by
  induction bits generalizing acc with
  | nil => rfl
  | cons bit bits ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
    rw [List.foldl_cons]
    have hh : (bit :: acc).length ≤ b := by simp only [List.length_append] at h; omega
    have ha : advance (some (⟨acc, by simp only [List.length_cons] at hh; omega⟩ : Buffer b)) bit = some ⟨bit :: acc, hh⟩ := by
      change (if h' : (bit :: acc).length ≤ b then some (⟨bit :: acc, h'⟩ : Buffer b)
        else none) = some ⟨bit :: acc, hh⟩
      rw [dif_pos hh]
    rw [ha]
    exact ih _ h

/-- A machine discards the first delimited block and keeps a fixed-capacity
buffer for the binary seed. It emits the corresponding fixed table entry. -/
private theorem finite_table {n : ℕ} (table : Fin n → List Bool) :
    ∃ f : (List Bool × ℕ) → List Bool, IsPolyTime f ∧
      ∀ (u : List Bool) (i : Fin n), f (u, i) = table i := by
  classical
  let b := Finset.univ.sup (fun i : Fin n => (bitEncode (i : ℕ)).length)
  let : Fintype (Buffer b) := @Fintype.ofFinite _ (buffer_finite b)
  let State := Option (Buffer b)
  let Label := Bool ⊕ State
  let Var := State × Option Bool
  let Stack : Unit → Type := fun _ => Bool
  let empty : State := some ⟨[], Nat.zero_le b⟩
  let initial : Var := (empty, none)
  let select (s : State) : List Bool :=
    match s with
    | none => []
    | some bits =>
      match bitDecode (α := ℕ) bits.val.reverse with
      | none => []
      | some j => if hj : j < n then table ⟨j, hj⟩ else []
  let emit (bits : List Bool) : TM2.Stmt Stack Label Var :=
    bits.foldr (fun bit rest => .push () (fun _ => bit) rest)
      (.load (fun _ => initial) .halt)
  let prog : Label → TM2.Stmt Stack Label Var :=
    fun label => match label with
    | .inl false =>
      .pop () (fun s o => (s.1, o)) <|
        .branch (fun s => s.2 == some true)
          (.pop () (fun _ _ => initial) (.goto (fun _ => .inl false)))
          (.load (fun _ => initial) (.goto (fun _ => .inl true)))
    | .inl true =>
      .pop () (fun s o => (s.1, o)) <|
        .branch (fun s => s.2.isSome)
          (.load (fun s => (advance s.1 (s.2.getD false), none))
            (.goto (fun _ => .inl true)))
          (.goto (fun s => .inr s.1))
    | .inr s => emit (bitEncode (select s)).reverse
  let M : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := Stack
      Λ := Label
      main := .inl false
      σ := Var
      initialState := initial
      Γk₀Fin := inferInstanceAs (Fintype Bool)
      m := prog }
  let cfg (label : Option Label) (s : State) (input : List Bool) : M.Cfg :=
    ⟨label, (s, none), fun _ => input⟩
  have step_prefix_bit (bit : Bool) (rest : List Bool) :
      M.step (cfg (some (.inl false)) empty (true :: bit :: rest)) =
        some (cfg (some (.inl false)) empty rest) := by
    rfl
  have step_prefix_end (rest : List Bool) :
      M.step (cfg (some (.inl false)) empty (false :: rest)) =
        some (cfg (some (.inl true)) empty rest) := by
    rfl
  have step_scan_bit (s : State) (bit : Bool) (rest : List Bool) :
      M.step (cfg (some (.inl true)) s (bit :: rest)) =
        some (cfg (some (.inl true)) (advance s bit) rest) := by
    rfl
  have step_scan_end (s : State) :
      M.step (cfg (some (.inl true)) s []) = some (cfg (some (.inr s)) s []) := by
    rfl
  have step_emit_aux (bits acc : List Bool) (v : Var) :
      TM2.stepAux (emit bits) v (fun _ => acc) = cfg none empty (bits.reverse ++ acc) := by
    induction bits generalizing acc with
    | nil => rfl
    | cons bit bits ih =>
      simp only [emit, List.foldr_cons, TM2.stepAux, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      have h : Function.update (fun _ : Unit => acc) () (bit :: acc) =
          fun _ => bit :: acc := by funext u; cases u; simp
      rw [h]
      exact ih _
  have step_emit (s : State) :
      M.step (cfg (some (.inr s)) s []) = some (cfg none empty (bitEncode (select s))) := by
    change @some M.Cfg (TM2.stepAux (emit (bitEncode (select s)).reverse) (s, none) (fun _ => [])) = _
    simpa only [List.reverse_reverse, List.append_nil] using
      congrArg (fun c : M.Cfg => some c) (step_emit_aux (bitEncode (select s)).reverse [] (s, none))
  have prefix_run (head rest : List Bool) :
      ∃ t ≤ head.length + 1, (flip bind M.step)^[t]
          (some (cfg (some (.inl false)) empty (delimit head ++ rest))) =
        some (cfg (some (.inl true)) empty rest) := by
    induction head with
    | nil => exact rIn_single (step_prefix_end rest)
    | cons bit head ih =>
      simpa only [delimit, List.cons_append, List.length_cons, Nat.add_assoc, Nat.add_comm 1]
        using rIn_trans (rIn_single (step_prefix_bit bit (delimit head ++ rest))) ih
  have scan_run (bits : List Bool) (s : State) :
      ∃ t ≤ bits.length, (flip bind M.step)^[t] (some (cfg (some (.inl true)) s bits)) =
        some (cfg (some (.inl true)) (bits.foldl advance s) []) := by
    induction bits generalizing s with
    | nil => exact ⟨0, Nat.zero_le _, rfl⟩
    | cons bit bits ih =>
      simpa only [List.foldl_cons, List.length_cons, Nat.add_comm 1] using
        rIn_trans (rIn_single (step_scan_bit s bit bits)) (ih (advance s bit))
  let f (input : List Bool × ℕ) :=
    select ((bitEncode input.2).foldl advance empty)
  refine ⟨f, ?_, ?_⟩
  · refine ⟨⟨⟨M, Equiv.refl Bool, Equiv.refl Bool⟩, Polynomial.X + 3, fun input => ?_⟩⟩
    let head := bitEncode input.1
    let bits := bitEncode input.2
    let s := bits.foldl advance empty
    have run := rIn_trans
      (rIn_trans (rIn_trans (prefix_run head bits) (scan_run bits empty))
        (rIn_single (step_scan_end s))) (rIn_single (step_emit s))
    have hbound : head.length + 1 + bits.length + 1 + 1 ≤
        (Polynomial.X + 3 : Polynomial ℕ).eval (bitEncode input).length := by
      change _ ≤ (Polynomial.X + 3 : Polynomial ℕ).eval (delimit head ++ bits).length
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
        List.length_append, length_delimit]
      omega
    apply Classical.choice
    obtain ⟨t, ht, hrun⟩ := rIn_mono run hbound
    refine ⟨⟨⟨t, ?_⟩, ht⟩⟩
    have hinit : initList M (delimit head ++ bits) =
        cfg (some (.inl false)) empty (delimit head ++ bits) := by
      rfl
    have hhalt : haltList M (bitEncode (f input)) = cfg none empty (bitEncode (select s)) := by
      rfl
    change (flip bind M.step)^[t] (some (initList M (List.map id (delimit head ++ bits)))) =
      some (haltList M (List.map id (bitEncode (f input))))
    simpa only [List.map_id, hinit, hhalt] using hrun
  · intro u i
    have h : ((bitEncode (i : ℕ)).reverse ++ []).length ≤ b := by
      simpa only [List.append_nil, List.length_reverse] using
        (Finset.le_sup (s := Finset.univ) (f := fun i : Fin n => (bitEncode (i : ℕ)).length)
          (Finset.mem_univ i))
    change select ((bitEncode (i : ℕ)).foldl advance empty) = table i
    rw [fold_buffer _ [] h]
    simp [select, i.isLt]

private def accepted (R : (List Bool × List Bool) → Bool) (x : List Bool) (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun r : Fin m → Bool => R (x, List.ofFn r) = true)).card

/-- The exact constant-randomness hypothesis proposed in PR #144906. -/
theorem constant_randomness : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1.H1 := by
  classical
  intro p R hp _
  obtain ⟨m, rfl⟩ := Polynomial.natDegree_eq_zero.mp hp
  let e : Fin (2 ^ m) ≃ (Fin m → Bool) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin m → Bool) = 2 ^ m)).symm
  obtain ⟨f, hf, htable⟩ := finite_table (fun i => List.ofFn (e i))
  refine ⟨Polynomial.C (2 ^ m), f, hf, ?_⟩
  intro x
  refine ⟨by rw [Polynomial.eval_C]; positivity, ?_, ?_⟩
  · simp only [Polynomial.eval_C]
    intro i hi
    rw [htable _ ⟨i, hi⟩, List.length_ofFn]
  · change |(((Finset.range ((Polynomial.C (2 ^ m)).eval x.length)).filter
        (fun i => R (x, f (List.replicate x.length false, i)) = true)).card : ℚ) / (((Polynomial.C (2 ^ m)).eval x.length : ℕ) : ℚ) -
      (accepted R x ((Polynomial.C m).eval x.length) : ℚ) /
        (2 : ℚ) ^ ((Polynomial.C m).eval x.length)| < (1 : ℚ) / 6
    simp only [Polynomial.eval_C]
    unfold accepted
    have hc : ((Finset.range (2 ^ m)).filter (fun i => R (x, f (List.replicate x.length false, i)) = true)).card =
        (Finset.univ.filter (fun r : Fin m → Bool => R (x, List.ofFn r) = true)).card := by
      apply Finset.card_bij (fun i hi => e ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← htable _ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩]
        exact (Finset.mem_filter.mp hi).2
      · intro i hi j hj h
        exact congrArg Fin.val (e.injective h)
      · intro r hr
        let i := e.symm r
        have he : e i = r := e.apply_symm_apply r
        refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ?_⟩, he⟩
        rw [htable _ i, he]
        exact (Finset.mem_filter.mp hr).2
    rw [hc, Nat.cast_pow, Nat.cast_ofNat, sub_self, abs_zero]
    norm_num


end ConstantRandomness

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1.H1 :=
  ConstantRandomness.constant_randomness
