import CubicVerifierIndex
import CubicVerifierQuantifiers
import CubicVerifierRange

/-! Polynomial-time verification of three-edge-colorability in the catalogue's
canonical bitstring encoding and deterministic TM2 machine model. -/
namespace CubicVerifierTime

open ComplexityTheory PolyTimeSqrtH4Proof CubicColorCertificate

private abbrev Word := List Bool

/-- A computation together with its polynomial-time machine. Keeping the
function in the pair lets each occurrence of a bound vertex use the same input. -/
private structure Computation (α β : Type) [BitstringEncoding α] [BitstringEncoding β] where
  run : α → β
  time : IsPolyTime run

private abbrev C := Computation
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def original : C α α := ⟨id, isPolyTime_id⟩
private def boundVar : C (α × ℕ) ℕ := ⟨Prod.snd, isPolyTime_snd⟩
private def outer (f : C α β) : C (α × γ) β :=
  ⟨fun p => f.run p.1, isPolyTime_comp isPolyTime_fst f.time⟩
private def constant (v : β) : C α β := ⟨fun _ => v, isPolyTime_const v⟩
private def choose (b : C α Bool) (yes no : C α β) : C α β :=
  ⟨fun x => if b.run x then yes.run x else no.run x, isPolyTime_ite b.time yes.time no.time⟩
private def both (f g : C α Bool) : C α Bool :=
  ⟨fun x => f.run x && g.run x, by
    convert isPolyTime_ite f.time g.time (isPolyTime_const false) using 1
    funext x
    cases f.run x <;> rfl⟩
private def neg (f : C α Bool) : C α Bool :=
  ⟨fun x => !f.run x, by
    convert isPolyTime_ite f.time (isPolyTime_const false) (isPolyTime_const true) using 1
    funext x
    cases f.run x <;> rfl⟩
private def implies (f g : C α Bool) : C α Bool :=
  ⟨fun x => decide (f.run x = true → g.run x = true), by
    convert isPolyTime_ite f.time g.time (isPolyTime_const true) using 1
    funext x
    cases f.run x <;> cases g.run x <;> decide⟩
private def equalBits (f g : C α Bool) : C α Bool :=
  ⟨fun x => decide (f.run x = g.run x), by
    convert isPolyTime_ite f.time g.time (neg g).time using 1
    funext x
    change decide (f.run x = g.run x) = if f.run x then g.run x else !g.run x
    cases f.run x <;> cases g.run x <;> decide⟩
private def equalNat (f g : C α ℕ) : C α Bool :=
  ⟨fun x => decide (f.run x = g.run x), by
    simpa only [Bool.beq_eq_decide_eq] using isPolyTime_comp (isPolyTime_pair f.time g.time)
      PNPResearch.TypedSubsetSumVerifier.isPolyTime_natEq⟩
private def add (f g : C α ℕ) : C α ℕ :=
  ⟨fun x => f.run x + g.run x, isPolyTime_comp (isPolyTime_pair f.time g.time) isPolyTime_addNat⟩
private def mul (f g : C α ℕ) : C α ℕ :=
  ⟨fun x => f.run x * g.run x, isPolyTime_comp (isPolyTime_pair f.time g.time) isPolyTime_mulNat⟩
private def bit (w : C α Word) (k : C α ℕ) : C α Bool :=
  ⟨fun x => (w.run x)[k.run x]?.getD false,
    isPolyTime_comp (isPolyTime_pair w.time k.time) CubicVerifierIndex.lookup_time⟩

private def vertices (w : C α Word) : C α ℕ :=
  ⟨fun x => order (w.run x), isPolyTime_comp w.time CubicVerifierMachine.order_time⟩
private def matrix (w : C α Word) : C α Word :=
  ⟨fun x => (w.run x).drop (order (w.run x) + 1),
    isPolyTime_comp w.time CubicVerifierMachine.matrix_time⟩
private def every (w : C α Word) (test : C (α × ℕ) Bool) : C α Bool :=
  ⟨fun x => decide (∀ i : Fin (order (w.run x)), test.run (x, i.val) = true),
    CubicVerifierQuantifiers.forall_time (fun x => order (w.run x)) test.run (isPolyTime_comp (f := w.run)
      (g := fun word : Word => List.range (order word)) w.time CubicVerifierRange.vertices_time)
      test.time⟩
private def count (w : C α Word) (test : C (α × ℕ) Bool) : C α ℕ :=
  ⟨fun x => (Finset.univ.filter (fun i : Fin (order (w.run x)) => test.run (x, i.val) = true)).card,
    CubicVerifierQuantifiers.count_time (fun x => order (w.run x)) test.run (isPolyTime_comp (f := w.run)
      (g := fun word : Word => List.range (order word)) w.time CubicVerifierRange.vertices_time)
      test.time⟩

private def offset (w : C α Word) (u v : C α ℕ) := add v (mul (vertices w) u)
private def adjacent (w : C α Word) (u v : C α ℕ) := bit (matrix w) (offset w u v)
private def label (w cert : C α Word) (u v : C α ℕ) : C α ℕ :=
  let k := offset w u v
  let n := vertices w
  choose (bit cert k) (constant 0)
    (choose (bit cert (add (mul n n) k)) (constant 1) (constant 2))

private def symmetricRow (w : C α Word) (u : C α ℕ) : C α Bool :=
  every w (equalBits (adjacent (outer w) (outer u) boundVar)
    (adjacent (outer w) boundVar (outer u)))
private def cubicRow (w : C α Word) (u : C α ℕ) : C α Bool :=
  equalNat (count w (adjacent (outer w) (outer u) boundVar)) (constant 3)

private def sizeGuard : C Word Bool := ⟨_, CubicVerifierMachine.graph_size_time⟩
private def validMachine : C Word Bool :=
  both sizeGuard (both (every original (neg (adjacent (outer original) boundVar boundVar)))
    (both (every original (symmetricRow (outer original) boundVar))
      (every original (cubicRow (outer original) boundVar))))

private def matchAt (w cert : C α Word) (u v : C α ℕ) :=
  implies (adjacent w u v) (equalNat (label w cert u v) (label w cert v u))
private def properAt (w cert : C α Word) (u v t : C α ℕ) :=
  implies (adjacent w u v) (implies (adjacent w u t)
    (implies (neg (equalNat v t)) (neg (equalNat (label w cert u v) (label w cert u t)))))
private def matchingRow (w cert : C α Word) (u : C α ℕ) :=
  every w (matchAt (outer w) (outer cert) (outer u) boundVar)
private def properPair (w cert : C α Word) (u v : C α ℕ) :=
  every w (properAt (outer w) (outer cert) (outer u) (outer v) boundVar)
private def properRow (w cert : C α Word) (u : C α ℕ) :=
  every w (properPair (outer w) (outer cert) (outer u) boundVar)

private def instanceWord : C (Word × Word) Word := ⟨Prod.fst, isPolyTime_fst⟩
private def witness : C (Word × Word) Word := ⟨Prod.snd, isPolyTime_snd⟩
private def certificateGuard : C (Word × Word) Bool := ⟨_, CubicVerifierMachine.certificate_size_time⟩
private def colorMachine : C (Word × Word) Bool :=
  both certificateGuard (both
    (every instanceWord (matchingRow (outer instanceWord) (outer witness) boundVar))
    (every instanceWord (properRow (outer instanceWord) (outer witness) boundVar)))

/-- The exact row-major bit addressed by the original graph-format predicate. -/
private def aBit (w : Word) (u v : ℕ) : Bool :=
  (w.drop (order w + 1))[v + order w * u]?.getD false

private def colorNat (cert : Word) (n u v : ℕ) : ℕ :=
  let k := v + n * u
  if cert[k]?.getD false then 0 else if cert[n*n+k]?.getD false then 1 else 2

private theorem color_val (cert : Word) {n : ℕ} (u v : Fin n) :
    (colorAt cert u v).val = colorNat cert n u.val v.val := by
  change (if cert[v.val + n*u.val]?.getD false then (0 : Fin 3) else
    if cert[n*n+(v.val + n*u.val)]?.getD false then 1 else 2).val = _
  by_cases h : cert[v.val + n*u.val]?.getD false = true
  · simp [colorNat, h]
  · by_cases j : cert[n*n+(v.val + n*u.val)]?.getD false = true <;> simp [colorNat, h, j]

theorem valid_time : IsPolyTime valid := by
  convert validMachine.time using 1
  funext w
  apply Bool.eq_iff_iff.mpr
  let n := order w
  let h := w.take (n+1) = List.replicate n true ++ [false]
  let s := (w.drop (n+1)).length = n*n
  let d (u : Fin n) := (Finset.univ.filter (fun v : Fin n => aBit w u v = true)).card
  change (decide (h ∧ s ∧ (∀ u : Fin n, aBit w u u = false) ∧
    (∀ u v : Fin n, aBit w u v = aBit w v u) ∧ ∀ u : Fin n, d u = 3) = true) ↔
    (decide (h ∧ s) && (decide (∀ u : Fin n, (!aBit w u u) = true) &&
      (decide (∀ u : Fin n, decide (∀ v : Fin n, decide (aBit w u v = aBit w v u) = true) = true) &&
       decide (∀ u : Fin n, decide (d u = 3) = true)))) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]

private theorem both_true (f g : C α Bool) (x : α) :
    (both f g).run x = true ↔ f.run x = true ∧ g.run x = true := Bool.and_eq_true_iff

private theorem every_true (w : C α Word) (f : C (α × ℕ) Bool) (x : α) :
    (every w f).run x = true ↔ ∀ i : Fin (order (w.run x)), f.run (x, i.val) = true := by
  change decide _ = true ↔ _
  exact decide_eq_true_iff

private theorem match_true (w cert : C α Word) (u v : C α ℕ) (x : α) :
    (matchAt w cert u v).run x = true ↔ aBit (w.run x) (u.run x) (v.run x) = true →
      colorNat (cert.run x) (order (w.run x)) (u.run x) (v.run x) =
      colorNat (cert.run x) (order (w.run x)) (v.run x) (u.run x) := by
  change decide (_ → decide (_ = _) = true) = true ↔ _
  simp only [decide_eq_true_eq]
  rfl

private theorem proper_true (w cert : C α Word) (u v t : C α ℕ) (x : α) :
    (properAt w cert u v t).run x = true ↔ aBit (w.run x) (u.run x) (v.run x) = true →
      aBit (w.run x) (u.run x) (t.run x) = true → v.run x ≠ t.run x →
      colorNat (cert.run x) (order (w.run x)) (u.run x) (v.run x) ≠
      colorNat (cert.run x) (order (w.run x)) (u.run x) (t.run x) := by
  change decide (_ → decide (_ → decide ((!decide (_ = _)) = true →
    (!decide (_ = _)) = true) = true) = true) = true ↔ _
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  rfl

private theorem color_spec (w cert : Word) :
    verify w cert = true ↔
      cert.length = 2 * order w * order w ∧
      (∀ u v : Fin (order w), aBit w u v = true → colorAt cert u v = colorAt cert v u) ∧
      ∀ u v t : Fin (order w), aBit w u v = true → aBit w u t = true → v ≠ t →
        colorAt cert u v ≠ colorAt cert u t := by
  change decide _ = true ↔ _
  exact decide_eq_true_iff

private theorem same_label (cert : Word) {n : ℕ} (u v s t : Fin n) :
    colorAt cert u v = colorAt cert s t ↔
    colorNat cert n u v = colorNat cert n s t := by
  rw [← Fin.val_inj, color_val, color_val]

private theorem machine_spec (w cert : Word) :
    colorMachine.run (w, cert) = true ↔
      cert.length = 2 * order w * order w ∧
      (∀ u v : Fin (order w), aBit w u v = true →
        colorNat cert (order w) u v = colorNat cert (order w) v u) ∧
      ∀ u v t : Fin (order w), aBit w u v = true → aBit w u t = true → v.val ≠ t.val →
        colorNat cert (order w) u v ≠ colorNat cert (order w) u t := by
  simp only [colorMachine, both_true, matchingRow, properRow, properPair, every_true,
    match_true, proper_true, certificateGuard, decide_eq_true_eq, outer, boundVar,
    instanceWord, witness]

theorem color_time : IsPolyTime (fun p : Word × Word => verify p.1 p.2) := by
  have h : (fun p : Word × Word => verify p.1 p.2) = colorMachine.run := by
    funext ⟨w, cert⟩
    apply Bool.eq_iff_iff.mpr
    rw [color_spec, machine_spec]
    simp only [ne_eq, same_label, Fin.val_inj]
  rw [h]
  exact colorMachine.time

/-- The deterministic machine for the original two-input verifier, on all words. -/
theorem verifyComplement_time : IsPolyTime (fun p : Word × Word => verifyComplement p.1 p.2) := by
  have emptyTime : IsPolyTime (fun p : Word × Word => p.2.isEmpty) := by
    let len : C (Word × Word) ℕ := ⟨fun p => p.2.length,
      isPolyTime_comp isPolyTime_snd isPolyTime_listLength⟩
    convert (equalNat len (constant 0)).time using 1
    funext p
    change p.2.isEmpty = decide (p.2.length = 0)
    cases p.2 <;> rfl
  exact isPolyTime_ite (isPolyTime_comp isPolyTime_fst valid_time) color_time emptyTime

/-- The language of valid, non-three-edge-colorable cubic graphs belongs to coNP. -/
theorem cubic_language_mem_coNP : CubicProofLanguage.language ∈ coNP :=
  coNP_of_verifier_polytime verifyComplement_time

#print axioms valid_time
#print axioms color_time
#print axioms verifyComplement_time
#print axioms cubic_language_mem_coNP

end CubicVerifierTime
