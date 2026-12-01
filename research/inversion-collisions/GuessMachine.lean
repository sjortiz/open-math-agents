import OMAReductions.R_ComplexityTheory_P_ne_NP_R4

/-! The random-guess inverter for the exact R4 experiment.

The TM2 structure is adapted from the tagged-input scanner in the merged R4.H2 proof.
That scanner emits the first two fields. Here the scanner discards them and emits the third.
-/

namespace PnpRandomGuess

open Turing

abbrev Word := List Bool
abbrev Arg := ℕ × Word × Word

def inputCode (p : Arg) : List (Option Bool) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some

def guess (p : Arg) : Word := p.2.2

def Run {α : Type} (step : α → Option α) (a b : α) (bound : Nat) : Prop :=
  ∃ t ≤ bound, (flip bind step)^[t] (some a) = some b

theorem Run.one {α : Type} {f : α → Option α} {a b : α} (h : f a = some b) : Run f a b 1 :=
  ⟨1,le_rfl,h⟩

theorem Run.trans {α : Type} {f : α → Option α} {a b c : α} {i j : Nat}
    (h : Run f a b i) (g : Run f b c j) : Run f a c (i+j) := by
  obtain ⟨k,hk,he⟩ := h
  obtain ⟨l,hl,hg⟩ := g
  exact ⟨l+k, by omega, by rw [Function.iterate_add_apply,he,hg]⟩

inductive Tape | input | rev | out deriving DecidableEq
inductive Stage | budget | image | coins deriving DecidableEq
instance : Fintype Tape := ⟨{.input,.rev,.out}, by rintro (_|_|_) <;> simp⟩
instance : Fintype Stage := ⟨{.budget,.image,.coins}, by rintro (_|_|_) <;> simp⟩

abbrev alph : Tape → Type | .input => Option Bool | .rev | .out => Bool

def transition : Stage → Option Bool → Stage × Word
  | .budget, none => (.image, [])
  | .budget, some _ => (.budget, [])
  | .image, none => (.coins, [])
  | .image, some _ => (.image, [])
  | .coins, none => (.coins, [])
  | .coins, some b => (.coins, [b])

def scan : Stage → List (Option Bool) → Word
  | _, [] => []
  | q, a::t => (transition q a).2 ++ scan (transition q a).1 t

private theorem coins_ok (r : Word) : scan .coins (r.map some) = r := by
  induction r with
  | nil => rfl
  | cons b t ih => exact congrArg (b :: ·) ih

private theorem image_ok (w r : Word) : scan .image (w.map some ++ none :: r.map some) = r := by
  induction w with
  | nil => exact coins_ok r
  | cons _ _ ih => exact ih

private theorem budget_ok (n : ℕ) (w r : Word) :
    scan .budget (List.replicate n (some true) ++ none :: (w.map some ++ none :: r.map some)) =
      r := by
  induction n with
  | zero => exact image_ok w r
  | succ n ih => exact ih

private theorem scan_correct (p : Arg) : scan .budget (inputCode p) = guess p := by
  rcases p with ⟨n, w, r⟩
  simpa only [inputCode, guess, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    using budget_ok n w r

private theorem length_le (p : Arg) : (guess p).length ≤ (inputCode p).length := by
  simp only [guess, inputCode, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, List.length_map]
  omega

abbrev Stmt := TM2.Stmt alph (Option Stage) (Option (Option Bool))
def emit (bits : Word) (cont : Stmt) : Stmt := bits.foldr (fun b k => .push .rev (fun _ => b) k) cont
def act (q : Stage) (a : Option Bool) : Stmt :=
  emit (transition q a).2 (.goto fun _ => some (transition q a).1)

def prog : Option Stage → Stmt
  | some q => .pop .input (fun _ v => v) <| .branch Option.isSome
      (.branch (fun v => v.join.isSome)
        (.branch (fun v => v.join.getD false) (act q (some true)) (act q (some false)))
        (act q none))
      (.goto fun _ => none)
  | none => .pop .rev (fun _ o => o.map some) <| .branch Option.isSome
      (.push .out (fun o => o.join.getD false) (.goto fun _ => none))
      (.load (fun _ => none) .halt)

def tm : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .out
  Γ := alph
  Λ := Option Stage
  main := some .budget
  σ := Option (Option Bool)
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
  m := prog

def mem (i : List (Option Bool)) (r o : Word) : (k : Tape) → List (alph k)
  | .input => i | .rev => r | .out => o

@[simp] private theorem read_i (i : List (Option Bool)) (r o : Word) : mem i r o .input = i := rfl
@[simp] private theorem read_r (i : List (Option Bool)) (r o : Word) : mem i r o .rev = r := rfl
@[simp] private theorem read_o (i : List (Option Bool)) (r o : Word) : mem i r o .out = o := rfl
@[simp] private theorem put_i (i j : List (Option Bool)) (r o : Word) :
    Function.update (mem i r o) .input j = mem j r o := by funext k; cases k <;> rfl
@[simp] private theorem put_r (i : List (Option Bool)) (r o r' : Word) :
    Function.update (mem i r o) .rev r' = mem i r' o := by funext k; cases k <;> rfl
@[simp] private theorem put_o (i : List (Option Bool)) (r o o' : Word) :
    Function.update (mem i r o) .out o' = mem i r o' := by funext k; cases k <;> rfl

def cfg (q : Option (Option Stage)) (v : Option (Option Bool)) (i : List (Option Bool))
    (r o : Word) : tm.Cfg := ⟨q,v,mem i r o⟩

private theorem emit_eval (w : Word) (cont : Stmt) (v : Option (Option Bool))
    (i : List (Option Bool)) (r o : Word) :
    TM2.stepAux (emit w cont) v (mem i r o) = TM2.stepAux cont v (mem i (w.reverse ++ r) o) := by
  induction w generalizing r with
  | nil => rfl
  | cons b t ih =>
    change TM2.stepAux (.push .rev (fun _ => b) (emit t cont)) _ _ = _
    simp [TM2.stepAux, ih, List.reverse_cons, List.append_assoc]

private theorem read_run (q : Stage) (i : List (Option Bool)) (a : Word) (v : Option (Option Bool)) :
    Run tm.step (cfg (some (some q)) v i a []) (cfg (some none) none [] ((scan q i).reverse ++ a) [])
      (i.length+1) := by
  induction i generalizing q a v with
  | nil =>
    apply Run.one
    change some (TM2.stepAux (prog (some q)) v (mem [] a [])) = _
    simp [prog, TM2.stepAux, scan, cfg]; rfl
  | cons b t ih =>
    have one : Run tm.step (cfg (some (some q)) v (b::t) a [])
        (cfg (some (some (transition q b).1)) (some b) t ((transition q b).2.reverse ++ a) []) 1 := by
      apply Run.one
      change some (TM2.stepAux (prog (some q)) v (mem (b::t) a [])) = _
      cases b with
      | none => simp [prog, act, TM2.stepAux, emit_eval, cfg]; rfl
      | some b => cases b <;> simp [prog, act, TM2.stepAux, emit_eval, cfg] <;> rfl
    have rest := ih (transition q b).1 ((transition q b).2.reverse ++ a) (some b)
    simpa [scan, List.reverse_append, List.append_assoc, Nat.add_comm] using one.trans rest

private theorem move_run (a o : Word) (v : Option (Option Bool)) :
    Run tm.step (cfg (some none) v [] a o) (cfg none none [] [] (a.reverse ++ o)) (a.length+1) := by
  induction a generalizing o v with
  | nil =>
    apply Run.one
    change some (TM2.stepAux (prog none) v (mem [] [] o)) = _
    simp [prog, TM2.stepAux, cfg]; rfl
  | cons b t ih =>
    have one : Run tm.step (cfg (some none) v [] (b::t) o)
        (cfg (some none) (some (some b)) [] t (b::o)) 1 := by
      apply Run.one
      change some (TM2.stepAux (prog none) v (mem [] (b::t) o)) = _
      simp [prog, TM2.stepAux, cfg]; rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using one.trans (ih (b::o) (some (some b)))

noncomputable def guessMachine : TM2ComputableInPolyTime inputCode id guess where
  tm := tm
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2 * Polynomial.X + 2
  outputsFun p := by
    apply Classical.choice
    have init : initList tm (inputCode p) = cfg (some (some .budget)) none (inputCode p) [] [] := by
      apply congrArg (TM2.Cfg.mk (some (some Stage.budget)) (none : Option (Option Bool)))
      funext k; cases k <;> rfl
    have halt (o : Word) : haltList tm o = cfg none none [] [] o := by
      apply congrArg (TM2.Cfg.mk (none : Option (Option Stage)) (none : Option (Option Bool)))
      funext k; cases k <;> rfl
    have h₁ := read_run .budget (inputCode p) [] none
    simp only [List.append_nil] at h₁
    have h₂ := move_run (scan .budget (inputCode p)).reverse [] none
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h₂
    obtain ⟨k,hk,he⟩ := h₁.trans h₂
    refine ⟨⟨⟨k,?_⟩,?_⟩⟩
    · change (flip Bind.bind tm.step)^[k] (some (initList tm ((inputCode p).map id))) =
        some (haltList tm ((guess p).map id))
      erw [List.map_id, List.map_id, init, halt, ← scan_correct p]
      exact he
    · have hlen := length_le p
      rw [scan_correct] at hk
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      omega


#print axioms guessMachine

end PnpRandomGuess
