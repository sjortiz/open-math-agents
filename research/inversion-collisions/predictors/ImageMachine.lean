import OMAReductions.R_ComplexityTheory_P_ne_NP_R4

/-! Image projections for the exact R4 experiment.

The TM2 structure is adapted from the tagged-input scanner in the merged R4.H2 proof.
That scanner emits the first two fields. Here the scanner emits the image or a framed image-and-coin pair.
-/

namespace PnpPredictor

open Turing

abbrev Word := List Bool
abbrev Arg := ℕ × Word × Word

def inputCode (p : Arg) : List (Option Bool) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some

def readImage (p : Arg) : Word := p.2.1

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

/-- Frame the first field by emitting a true tag before each bit, then a false tag.
After the false tag, the second field is the raw suffix. -/
def encodeImageCoins (p : Word × Word) : Word :=
  p.1.flatMap (fun b => [true, b]) ++ false :: p.2

def readImageCoins (p : Arg) : Word × Word := p.2

private def scannerOutput (framed : Bool) (p : Arg) : Word :=
  if framed then encodeImageCoins (readImageCoins p) else readImage p

def transition (framed : Bool) : Stage → Option Bool → Stage × Word
  | .budget, none => (.image, [])
  | .budget, some _ => (.budget, [])
  | .image, none => (.coins, if framed then [false] else [])
  | .image, some b => (.image, if framed then [true, b] else [b])
  | .coins, none => (.coins, [])
  | .coins, some b => (.coins, if framed then [b] else [])

def scan (framed : Bool) : Stage → List (Option Bool) → Word
  | _, [] => []
  | q, a::t => (transition framed q a).2 ++ scan framed (transition framed q a).1 t

private theorem dropCoins_ok (r : Word) : scan false .coins (r.map some) = [] := by
  induction r with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem keepCoins_ok (r : Word) : scan true .coins (r.map some) = r := by
  induction r with
  | nil => rfl
  | cons b _ ih => exact congrArg (b :: ·) ih

private theorem image_ok (w r : Word) : scan false .image (w.map some ++ none :: r.map some) = w := by
  induction w with
  | nil => exact dropCoins_ok r
  | cons b _ ih => exact congrArg (b :: ·) ih

private theorem imageCoins_ok (w r : Word) :
    scan true .image (w.map some ++ none :: r.map some) = encodeImageCoins (w, r) := by
  induction w with
  | nil => exact congrArg (false :: ·) (keepCoins_ok r)
  | cons b t ih =>
    change true :: b :: scan true .image (t.map some ++ none :: r.map some) = _
    simpa only [encodeImageCoins, List.flatMap_cons, List.cons_append, List.nil_append] using
      congrArg (fun tail => true :: b :: tail) ih

private theorem budget_ok (framed : Bool) (n : ℕ) (w r : Word) :
    scan framed .budget (List.replicate n (some true) ++ none :: (w.map some ++ none :: r.map some)) =
      scan framed .image (w.map some ++ none :: r.map some) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem scan_correct (framed : Bool) (p : Arg) :
    scan framed .budget (inputCode p) = scannerOutput framed p := by
  rcases p with ⟨n, w, r⟩
  have h := budget_ok framed n w r
  simp only [inputCode, List.append_assoc, List.cons_append, List.nil_append]
  rw [h]
  cases framed
  · exact image_ok w r
  · exact imageCoins_ok w r

private theorem scan_length (framed : Bool) (q : Stage) (i : List (Option Bool)) :
    (scan framed q i).length ≤ 2 * i.length := by
  induction i generalizing q with
  | nil => simp [scan]
  | cons a t ih =>
    have hchunk : (transition framed q a).2.length ≤ 2 := by
      cases framed <;> cases q <;> cases a <;> simp [transition]
    have ht := ih (transition framed q a).1
    simp only [scan, List.length_append, List.length_cons]
    omega

abbrev Stmt := TM2.Stmt alph (Option Stage) (Option (Option Bool))
def emit (bits : Word) (cont : Stmt) : Stmt := bits.foldr (fun b k => .push .rev (fun _ => b) k) cont
def act (framed : Bool) (q : Stage) (a : Option Bool) : Stmt :=
  emit (transition framed q a).2 (.goto fun _ => some (transition framed q a).1)

def prog (framed : Bool) : Option Stage → Stmt
  | some q => .pop .input (fun _ v => v) <| .branch Option.isSome
      (.branch (fun v => v.join.isSome)
        (.branch (fun v => v.join.getD false) (act framed q (some true)) (act framed q (some false)))
        (act framed q none))
      (.goto fun _ => none)
  | none => .pop .rev (fun _ o => o.map some) <| .branch Option.isSome
      (.push .out (fun o => o.join.getD false) (.goto fun _ => none))
      (.load (fun _ => none) .halt)

def tm (framed : Bool) : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .out
  Γ := alph
  Λ := Option Stage
  main := some .budget
  σ := Option (Option Bool)
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
  m := prog framed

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

def cfg (framed : Bool) (q : Option (Option Stage)) (v : Option (Option Bool)) (i : List (Option Bool))
    (r o : Word) : (tm framed).Cfg := ⟨q,v,mem i r o⟩

private theorem emit_eval (w : Word) (cont : Stmt) (v : Option (Option Bool))
    (i : List (Option Bool)) (r o : Word) :
    TM2.stepAux (emit w cont) v (mem i r o) = TM2.stepAux cont v (mem i (w.reverse ++ r) o) := by
  induction w generalizing r with
  | nil => rfl
  | cons b t ih =>
    change TM2.stepAux (.push .rev (fun _ => b) (emit t cont)) _ _ = _
    simp [TM2.stepAux, ih, List.reverse_cons, List.append_assoc]

private theorem read_run (framed : Bool) (q : Stage) (i : List (Option Bool)) (a : Word) (v : Option (Option Bool)) :
    Run (tm framed).step (cfg framed (some (some q)) v i a []) (cfg framed (some none) none [] ((scan framed q i).reverse ++ a) [])
      (i.length+1) := by
  induction i generalizing q a v with
  | nil =>
    apply Run.one
    change some (TM2.stepAux (prog framed (some q)) v (mem [] a [])) = _
    simp [prog, TM2.stepAux, scan, cfg]; rfl
  | cons b t ih =>
    have one : Run (tm framed).step (cfg framed (some (some q)) v (b::t) a [])
        (cfg framed (some (some (transition framed q b).1)) (some b) t ((transition framed q b).2.reverse ++ a) []) 1 := by
      apply Run.one
      change some (TM2.stepAux (prog framed (some q)) v (mem (b::t) a [])) = _
      cases b with
      | none => simp [prog, act, TM2.stepAux, emit_eval, cfg]; rfl
      | some b => cases b <;> simp [prog, act, TM2.stepAux, emit_eval, cfg] <;> rfl
    have rest := ih (transition framed q b).1 ((transition framed q b).2.reverse ++ a) (some b)
    simpa [scan, List.reverse_append, List.append_assoc, Nat.add_comm] using one.trans rest

private theorem move_run (framed : Bool) (a o : Word) (v : Option (Option Bool)) :
    Run (tm framed).step (cfg framed (some none) v [] a o) (cfg framed none none [] [] (a.reverse ++ o)) (a.length+1) := by
  induction a generalizing o v with
  | nil =>
    apply Run.one
    change some (TM2.stepAux (prog framed none) v (mem [] [] o)) = _
    simp [prog, TM2.stepAux, cfg]; rfl
  | cons b t ih =>
    have one : Run (tm framed).step (cfg framed (some none) v [] (b::t) o)
        (cfg framed (some none) (some (some b)) [] t (b::o)) 1 := by
      apply Run.one
      change some (TM2.stepAux (prog framed none) v (mem [] (b::t) o)) = _
      simp [prog, TM2.stepAux, cfg]; rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using one.trans (ih (b::o) (some (some b)))

private noncomputable def scannerMachine {β : Type} (framed : Bool) (outputCode : β → Word)
    (f : Arg → β) (hCode : ∀ p, scannerOutput framed p = outputCode (f p)) :
    TM2ComputableInPolyTime inputCode outputCode f where
  tm := tm framed
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 3 * Polynomial.X + 2
  outputsFun p := by
    apply Classical.choice
    have init : initList (tm framed) (inputCode p) = cfg framed (some (some .budget)) none (inputCode p) [] [] := by
      apply congrArg (TM2.Cfg.mk (some (some Stage.budget)) (none : Option (Option Bool)))
      funext k; cases k <;> rfl
    have halt (o : Word) : haltList (tm framed) o = cfg framed none none [] [] o := by
      apply congrArg (TM2.Cfg.mk (none : Option (Option Stage)) (none : Option (Option Bool)))
      funext k; cases k <;> rfl
    have h₁ := read_run framed .budget (inputCode p) [] none
    simp only [List.append_nil] at h₁
    have h₂ := move_run framed (scan framed .budget (inputCode p)).reverse [] none
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h₂
    obtain ⟨k,hk,he⟩ := h₁.trans h₂
    refine ⟨⟨⟨k,?_⟩,?_⟩⟩
    · change (flip Bind.bind (tm framed).step)^[k] (some (initList (tm framed) ((inputCode p).map id))) =
        some (haltList (tm framed) ((outputCode (f p)).map id))
      erw [List.map_id, List.map_id, init, halt, ← hCode p, ← scan_correct framed p]
      exact he
    · have hlen := scan_length framed .budget (inputCode p)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      omega


noncomputable def imageMachine : TM2ComputableInPolyTime inputCode id readImage :=
  scannerMachine false id readImage (fun _ => rfl)

noncomputable def imageCoinsMachine :
    TM2ComputableInPolyTime inputCode encodeImageCoins readImageCoins :=
  scannerMachine true encodeImageCoins readImageCoins (fun _ => rfl)

#print axioms imageMachine
#print axioms imageCoinsMachine

end PnpPredictor
