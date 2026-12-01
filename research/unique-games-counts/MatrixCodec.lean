import Mathlib

namespace MatrixCodec

/-- Reading a table's forward vector in address order preserves the serialized row. -/
theorem forward_words {q : ℕ} (v : Vector (Fin q) q) (π : Equiv.Perm (Fin q))
    (agrees : ∀ i : Fin q, π i = v[i]) :
    (List.finRange q).map (fun i => (π i).val) = v.toList.map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simpa using congrArg Fin.val (agrees ⟨i, by simpa using hi⟩)

/-- Allocate the parity error after the amplification factor is known. -/
theorem error_budget (d : ℚ) (hd : 0 < d) (k : ℕ) (hk : 1 ≤ k) :
    ∃ ξ : ℚ, 0 < ξ ∧ ξ < 1/100 ∧ (k : ℚ) * ξ + d / 2 ≤ d := by
  have h : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  refine ⟨min (1/200) (d / (2*k)), lt_min (by norm_num) (by positivity), ?_, ?_⟩
  · exact (min_le_left ..).trans_lt (by norm_num)
  · have hb := (le_div_iff₀ (show (0 : ℚ) < 2*k by positivity)).mp
          (min_le_right (1/200 : ℚ) (d / (2*k)))
    linarith only [hb]

#print axioms forward_words
#print axioms error_budget
end MatrixCodec

namespace MatrixCodec

/-- Each position contributes separately, including repeated equal rows. -/
theorem sum_indicator_eq_countP {α : Type*} (rows : List α) (pass : α → Bool) :
    (∑ i : Fin rows.length, if pass rows[i] then (1 : ℝ) else 0) = rows.countP pass := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons] at *
    rw [Fin.sum_univ_succ]
    change (if pass x then (1 : ℝ) else 0) +
        (∑ i : Fin xs.length, if pass xs[i] then (1 : ℝ) else 0) = _
    rw [ih]
    cases hx : pass x <;> simp [hx, add_comm]

/-- The expanded upstream uniform probability, with the totalized empty sum equal to zero. -/
theorem uniform_probability_eq_countP {α : Type*} (rows : List α) (pass : α → Bool) :
    (∑ i : Fin rows.length, if pass rows[i] then 1 / (Fintype.card (Fin rows.length) : ℝ) else 0) =
      (rows.countP pass : ℝ) / rows.length := by
  rw [← sum_indicator_eq_countP, Finset.sum_div, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro i _
  cases pass rows[i] <;> simp

/-- The real maximum of uniform probabilities uses the same upper thresholds as
the catalogue's rational count ratios. -/
theorem uniform_optimum_le_iff {α A : Type*} [Fintype A] [Nonempty A]
    (rows : List α) (pass : A → α → Bool) (bound : ℚ) :
    Finset.univ.sup' Finset.univ_nonempty (fun a : A =>
      ∑ i : Fin rows.length, if pass a rows[i] then 1 / (Fintype.card (Fin rows.length) : ℝ) else 0)
      ≤ (bound : ℝ) ↔ ∀ a, (rows.countP (pass a) : ℚ) / rows.length ≤ bound := by
  classical
  simp only [Finset.sup'_le_iff, Finset.mem_univ, true_implies, uniform_probability_eq_countP]
  have cast (a : A) :
      (((rows.countP (pass a) : ℚ) / rows.length : ℚ) : ℝ) =
        (rows.countP (pass a) : ℝ) / rows.length := by push_cast; rfl
  simp_rw [← cast, Rat.cast_le]

/-- The target game's maximum number of satisfied occurrences, divided by list length,
reaches the lower threshold precisely when a catalogue labeling witnesses it. -/
theorem le_max_rate_iff {α A : Type*} [Fintype A] [Nonempty A]
    (rows : List α) (pass : A → α → Bool) (threshold : ℝ) :
    threshold ≤ ((Finset.univ.sup (fun a : A => rows.countP (pass a)) : ℕ) : ℝ) / rows.length ↔
      ∃ a, threshold ≤ (rows.countP (pass a) : ℝ) / rows.length := by
  classical
  constructor
  · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun a : A => rows.countP (pass a))
    rw [ha]
    exact fun h => ⟨a, h⟩
  · rintro ⟨a, ha⟩
    apply ha.trans
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.le_sup (f := fun a : A => rows.countP (pass a)) (Finset.mem_univ a)

#print axioms sum_indicator_eq_countP
#print axioms uniform_probability_eq_countP
#print axioms uniform_optimum_le_iff
#print axioms le_max_rate_iff
end MatrixCodec
