import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1
import OAI.Computability.UniqueGames.Model
import MatrixCodec
import OAI.Computability.UniqueGames.Soundness.ExpectationComparisonLemmas

/-! Machine encodings and quantitative bounds for the registered permutation-game target. -/

namespace MatrixCatalogueAdapter
open OMA.S_wp_unique_games_conjecture
open OAI.UniqueGamesTheorem.Foundations

abbrev Row (n : ℕ) := Fin n × Fin n × Fin n × Bool
abbrev Table := (n : ℕ) × {rows : List (Row n) // rows ≠ []}

def bits (t : Table) : List Bool :=
  ([t.1, t.2.val.length] ++ t.2.val.flatMap fun e =>
    [e.1.val, e.2.1.val, e.2.2.1.val, if e.2.2.2 then 1 else 0]).flatMap unary

def distinct (t : Table) : Prop :=
  ∀ e ∈ t.2.val, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1

def passes {n : ℕ} (a : Fin n → Bool) (e : Row n) : Bool :=
  (xor (xor (a e.1) (a e.2.1)) (a e.2.2.1)) == e.2.2.2

def success (t : Table) (a : Fin t.1 → Bool) : ℚ :=
  (t.2.val.countP (passes a) : ℚ) / t.2.val.length

abbrev Edge (n q : ℕ) := Fin n × Fin n × Equiv.Perm (Fin q)
abbrev Mat (q : ℕ) := (n : ℕ) × {es : List (Edge n q) // es ≠ []}

def mb {q : ℕ} (G : Mat q) : List Bool :=
  ([G.1,q,G.2.val.length] ++ G.2.val.flatMap fun e =>
    [e.1.val,e.2.1.val] ++ (List.finRange q).map fun i => (e.2.2 i).val).flatMap unary

noncomputable def frac {q : ℕ} (G : Mat q) (a : Fin G.1 → Fin q) : ℝ :=
  (G.2.val.countP (fun e => decide (a e.2.1 = e.2.2 (a e.1))) : ℝ) / G.2.val.length

def trans {q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2)) (G : Mat q) : Prop :=
  ∀ e ∈ G.2.val, ∃ v, ∀ i, c (e.2.2 i) = c i + v

/-- Read an upstream forward and inverse table as the catalogue's permutation. -/
def perm {q : ℕ} (p : Target.PermutationTable q) : Equiv.Perm (Fin q) where
  toFun i := p.images[i]
  invFun i := p.inverseImages[i]
  left_inv := p.leftInverse
  right_inv := p.rightInverse

def edge {n q : ℕ} (e : Target.Constraint n q) : Edge n q :=
  (e.source, e.target, perm e.permutation)

def game {q : ℕ} (G : Target.Instance q) : Mat q :=
  ⟨G.vertices, ⟨G.constraints.map edge, fun h => G.nonempty (List.map_eq_nil_iff.mp h)⟩⟩

theorem encodeWords_eq (ns : List ℕ) : Complexity.encodeWords ns = ns.flatMap unary := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [Complexity.encodeWords, Complexity.encodeWord, unary, ih]

theorem game_bits {q : ℕ} (G : Target.Instance q) :
    mb (game G) = Complexity.gameBits G := by
  unfold mb game Complexity.gameBits Complexity.gameWords
  simp only [encodeWords_eq, List.length_map, List.flatMap_map]
  congr 2
  apply List.flatMap_congr
  intro row _
  unfold Complexity.constraintWords Complexity.tableWords edge
  rw [MatrixCodec.forward_words row.permutation.images (perm row.permutation) (fun _ => rfl)]

theorem game_translations {q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2)) (G : Target.Instance q)
    (h : OAI.UniqueGamesTheorem.Integration.TranslationTarget.IsTranslationInstance c G) :
    trans c (game G) := by
  intro e he
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp he
  exact h row hrow

theorem game_count {n q : ℕ} (a : Fin n → Fin q) (rows : List (Target.Constraint n q)) :
    (rows.map edge).countP (fun e => decide (a e.2.1 = e.2.2 (a e.1))) =
      Target.countSatisfied a rows := by
  induction rows with
  | nil => rfl
  | cons e rows ih =>
    simp only [List.map_cons, List.countP_cons, Target.countSatisfied, ih]
    have h : decide (a (edge e).2.1 = (edge e).2.2 (a (edge e).1)) = e.satisfied a := by
      change decide (a e.target = e.permutation.images[a e.source]) =
        decide (e.permutation.images[a e.source] = a e.target)
      exact decide_eq_decide.mpr eq_comm
    simp [h, add_comm]

theorem game_fraction {q : ℕ} (G : Target.Instance q) (a : Fin G.vertices → Fin q) :
    frac (game G) a = (Target.countSatisfied a G.constraints : ℝ) / G.constraints.length := by
  simp only [frac, game, game_count, List.length_map]

/-- The maximum count, divided by the number of stored occurrences. -/
noncomputable def value {q : ℕ} (G : Target.Instance q) : ℝ :=
  ((Finset.univ.sup (fun a : Fin G.vertices → Fin q =>
    Target.countSatisfied a G.constraints) : ℕ) : ℝ) / G.constraints.length

theorem game_lower {q : ℕ} (hq : 0 < q) (G : Target.Instance q) (x : ℝ) :
    x ≤ value G ↔ ∃ a, x ≤ frac (game G) a := by
  let : Nonempty (Fin G.vertices → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  have h := MatrixCodec.le_max_rate_iff (G.constraints.map edge)
      (fun (a : Fin G.vertices → Fin q) e => decide (a e.2.1 = e.2.2 (a e.1))) x
  simp only [game_count, List.length_map] at h
  exact h.trans ⟨fun ⟨a, ha⟩ => ⟨a, (game_fraction G a).symm ▸ ha⟩,
    fun ⟨a, ha⟩ => ⟨a, game_fraction G a ▸ ha⟩⟩

theorem game_upper {q : ℕ} (hq : 0 < q) (G : Target.Instance q) (x : ℝ) :
    value G ≤ x ↔ ∀ a, frac (game G) a ≤ x := by
  constructor
  · intro h a
    exact ((game_lower hq G (frac (game G) a)).mpr ⟨a, le_rfl⟩).trans h
  · intro h
    obtain ⟨a, ha⟩ := (game_lower hq G (value G)).mp le_rfl
    exact ha.trans (h a)

open OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction (Incidence xorTriple)

/-- The occurrence is its list position. The variable is its table index. -/
def incidence (t : Table) : Incidence (Fin t.2.val.length) (Fin t.1) where
  name i j := if j = 0 then t.2.val[i].1
    else if j = 1 then t.2.val[i].2.1 else t.2.val[i].2.2.1
  rhs i := t.2.val[i].2.2.2

theorem incidence_injective (t : Table) (ht : distinct t) (i : Fin t.2.val.length) :
    Function.Injective ((incidence t).name i) := by
  obtain ⟨h₁, h₂, h₃⟩ := ht t.2.val[i] (List.getElem_mem i.isLt)
  intro j k hjk
  fin_cases j <;> fin_cases k <;> simp_all [incidence]

theorem incidence_agrees (t : Table) (a : Fin t.1 → Bool) (i : Fin t.2.val.length) :
    decide (xorTriple (fun j => a ((incidence t).name i j)) = (incidence t).rhs i) =
      passes a t.2.val[i] := by
  change decide ((xor (xor (a t.2.val[i].1) (a t.2.val[i].2.1))
    (a t.2.val[i].2.2.1)) = t.2.val[i].2.2.2) = passes a t.2.val[i]
  unfold passes
  cases (xor (xor (a t.2.val[i].1) (a t.2.val[i].2.1)) (a t.2.val[i].2.2.1)) <;>
    cases t.2.val[i].2.2.2 <;> rfl

noncomputable def parityValue (t : Table) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a : Fin t.1 → Bool =>
    ∑ i : Fin t.2.val.length,
      if decide (xorTriple (fun j => a ((incidence t).name i j)) = (incidence t).rhs i)
        then 1 / (Fintype.card (Fin t.2.val.length) : ℝ) else 0

theorem parity_upper (t : Table) (x : ℚ) :
    parityValue t ≤ (x : ℝ) ↔ ∀ a, success t a ≤ x := by
  simpa only [parityValue, incidence_agrees, success] using
    MatrixCodec.uniform_optimum_le_iff t.2.val passes x

def failure (t : Table) (a : Fin t.1 → Bool) : ℚ :=
  Finset.univ.expect fun i : Fin t.2.val.length => if passes a t.2.val[i] then 0 else 1

theorem failure_eq (t : Table) (a : Fin t.1 → Bool) :
    failure t a = 1 - success t a := by
  have hsum : ∀ rows : List (Row t.1),
      (∑ i : Fin rows.length, if passes a rows[i] then (0 : ℚ) else 1) =
        (rows.length : ℚ) - rows.countP (passes a) := by
    intro rows
    induction rows with
    | nil => simp
    | cons e rows ih =>
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      change (if passes a e then (0 : ℚ) else 1) +
        (∑ i : Fin rows.length, if passes a rows[i] then (0 : ℚ) else 1) = _
      rw [ih, List.countP_cons]
      cases passes a e <;> simp [Nat.cast_add]
      ring
  have hn : (t.2.val.length : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (List.length_pos_iff.mpr t.2.property)
  unfold failure success
  rw [Finset.expect, Finset.card_univ, Fintype.card_fin, hsum]
  change (t.2.val.length : ℚ)⁻¹ * ((t.2.val.length : ℚ) -
    t.2.val.countP (passes a)) = _
  field_simp

/-- Interface to the upstream fixed matrix parameters and addressed machine.
The four fields after the sizes correspond to the upstream machine, translation
invariant, completeness theorem and soundness theorem. -/
structure MatrixCertificate (p : ℚ) where
  k : ℕ
  s : ℕ
  k_pos : 1 ≤ k
  s_pos : 1 ≤ s
  c : Fin (2 ^ s) ≃ (Fin s → ZMod 2)
  run : Table → Target.Instance (2 ^ s)
  machine : PolyTime bits Complexity.gameBits run
  translations : ∀ t,
    OAI.UniqueGamesTheorem.Integration.TranslationTarget.IsTranslationInstance c (run t)
  completeness : ∀ t a (ξ : ℚ), failure t a ≤ ξ →
    1 - ((k : ℝ) * (ξ : ℝ) + (p : ℝ) / 2) ≤ value (run t)
  soundness : ∀ t, distinct t → parityValue t ≤ (4 : ℝ) / 5 →
    value (run t) ≤ (99 : ℝ) / 100

theorem registered_H1
    (certificates : ∀ p : ℚ, 0 < p → Nonempty (MatrixCertificate p)) :
    OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  change ∀ d : ℚ, 0 < d → ∃ ξ : ℚ, 0 < ξ ∧ ξ < 1 / 100 ∧
    ∃ (q s : ℕ) (_ : 2 ≤ q) (_ : 1 ≤ s) (c : Fin q ≃ (Fin s → ZMod 2))
      (f : Table → Mat q),
    PolyTime bits mb f ∧ (∀ t, trans c (f t)) ∧ ∀ t, distinct t →
      ((∃ a, 1 - ξ ≤ success t a) → ∃ a, 1 - (d : ℝ) ≤ frac (f t) a) ∧
      ((∀ a, success t a ≤ 4 / 5) → ∀ a, frac (f t) a ≤ 99 / 100)
  intro d hd
  obtain ⟨C⟩ := certificates d hd
  obtain ⟨ξ, hξ, hξ', hbudget⟩ := MatrixCodec.error_budget d hd C.k C.k_pos
  have hq : 2 ≤ 2 ^ C.s := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) C.s_pos
  refine ⟨ξ, hξ, hξ', 2 ^ C.s, C.s, hq, C.s_pos, C.c, game ∘ C.run,
    ?_, fun t => game_translations C.c (C.run t) (C.translations t), ?_⟩
  · obtain ⟨m, hm⟩ := C.machine
    refine ⟨{m with outputsFun := ?_}, hm⟩
    intro t
    rw [Function.comp_apply, game_bits]
    exact m.outputsFun t
  · intro t ht
    constructor
    · rintro ⟨a, ha⟩
      have hfail : failure t a ≤ ξ := by rw [failure_eq]; linarith
      have hreal : (C.k : ℝ) * (ξ : ℝ) + (d : ℝ) / 2 ≤ (d : ℝ) := by
        exact_mod_cast hbudget
      apply (game_lower (by omega) (C.run t) _).mp
      exact (sub_le_sub_left hreal 1).trans (C.completeness t a ξ hfail)
    · intro h
      have hparity := (parity_upper t (4 / 5)).mpr h
      norm_num at hparity
      exact (game_upper (by omega) (C.run t) _).mp (C.soundness t ht hparity)

#print axioms registered_H1

end MatrixCatalogueAdapter
