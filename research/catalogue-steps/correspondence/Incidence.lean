import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1

/-! The registered order-ten incidence condition is equivalent to the geometric one. -/

namespace PlaneTen

open Configuration

abbrev OrderTenExists : Prop :=
  ∃ (m : Membership (Fin 111) (Fin 111))
    (p : @ProjectivePlane (Fin 111) (Fin 111) m),
    @ProjectivePlane.order (Fin 111) (Fin 111) m p = 10

private theorem outside_union (s t : Finset (Fin 111))
    (hs : s.card ≤ 11) (ht : t.card ≤ 11) :
    ∃ x, x ∉ s ∧ x ∉ t := by
  classical
  by_contra! contra
  have hu : s ∪ t = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rw [Finset.mem_union]
    by_cases h : x ∈ s
    · exact Or.inl h
    · exact Or.inr (contra x h)
  have hcard := Finset.card_union_le s t
  rw [hu, Finset.card_univ, Fintype.card_fin] at hcard
  omega

private theorem ofMatrix (I : Fin 111 → Fin 111 → Bool)
    (rows : ∀ l, (Finset.univ.filter fun p => I l p = true).card = 11)
    (cols : ∀ p, (Finset.univ.filter fun l => I l p = true).card = 11)
    (rowPairs : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true)
    (colPairs : ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true) :
    OrderTenExists := by
  classical
  let m : Membership (Fin 111) (Fin 111) := ⟨fun l p => I l p = true⟩
  let := m
  let pts (l : Fin 111) := Finset.univ.filter fun p => I l p = true
  let lns (p : Fin 111) := Finset.univ.filter fun l => I l p = true
  have hp (l p : Fin 111) : p ∈ pts l ↔ p ∈ l := by
    change p ∈ pts l ↔ I l p = true
    simp [pts]
  have hl (p l : Fin 111) : l ∈ lns p ↔ p ∈ l := by
    change l ∈ lns p ↔ I l p = true
    simp [lns]
  let nd : Nondegenerate (Fin 111) (Fin 111) := {
    exists_point := fun l =>
      let ⟨p, hp', _⟩ := outside_union (pts l) ∅ (rows l).le (by simp)
      ⟨p, fun hp'' => hp' ((hp l p).mpr hp'')⟩
    exists_line := fun p =>
      let ⟨l, hl', _⟩ := outside_union (lns p) ∅ (cols p).le (by simp)
      ⟨l, fun hl'' => hl' ((hl p l).mpr hl'')⟩
    eq_or_eq := by
      intro p q l n hpl hql hpn hqn
      by_cases h : l = n
      · exact Or.inr h
      obtain ⟨x, _, hx⟩ := rowPairs l n h
      exact Or.inl ((hx p ⟨hpl, hpn⟩).trans (hx q ⟨hql, hqn⟩).symm)
  }
  let point (l n : Fin 111) (h : l ≠ n) : Fin 111 := Classical.choose (rowPairs l n h).exists
  let line (p q : Fin 111) (h : p ≠ q) : Fin 111 := Classical.choose (colPairs p q h).exists
  let plane : ProjectivePlane (Fin 111) (Fin 111) := {
    nd with
    mkPoint := fun {l n} h => point l n h
    mkPoint_ax := fun {l n} h => Classical.choose_spec (rowPairs l n h).exists
    mkLine := fun {p q} h => line p q h
    mkLine_ax := fun {p q} h => Classical.choose_spec (colPairs p q h).exists
    exists_config := by
      obtain ⟨p₂, ⟨h₂₀, h₂₁⟩, uniq⟩ := rowPairs 0 1 (by decide)
      have hc : 1 < (pts 0).card := by dsimp [pts]; rw [rows]; decide
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hc
      obtain ⟨p₃, hp₃, hp₃₂⟩ : ∃ p₃ ∈ pts 0, p₃ ≠ p₂ := by
        by_cases h : x = p₂
        · exact ⟨y, hy, fun hy₂ => hxy (h.trans hy₂.symm)⟩
        · exact ⟨x, hx, h⟩
      obtain ⟨p₁, h₁₀, h₁₁⟩ := outside_union (pts 0) (pts 1) (rows 0).le (rows 1).le
      obtain ⟨l₁, h₂l, h₃l⟩ := outside_union (lns p₂) (lns p₃) (cols p₂).le (cols p₃).le
      refine ⟨p₁, p₂, p₃, l₁, 0, 1, ?_, ?_, ?_, h₂₀, h₂₁, ?_, (hp 0 p₃).mp hp₃, ?_⟩
      · exact fun h => h₁₀ ((hp 0 p₁).mpr h)
      · exact fun h => h₁₁ ((hp 1 p₁).mpr h)
      · exact fun h => h₂l ((hl p₂ l₁).mpr h)
      · exact fun h => h₃l ((hl p₃ l₁).mpr h)
      · exact fun h => hp₃₂ (uniq p₃ ⟨(hp 0 p₃).mp hp₃, h⟩)
  }
  let := plane
  refine ⟨m, plane, ?_⟩
  have hcount := ProjectivePlane.pointCount_eq (Fin 111) (0 : Fin 111)
  have hrow : pointCount (Fin 111) (0 : Fin 111) = 11 := by
    rw [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have heq : (Finset.univ.filter fun x : Fin 111 => x ∈ (0 : Fin 111)) = pts 0 := by
      ext x
      simpa using (hp 0 x).symm
    rw [heq]
    exact rows 0
  rw [hrow] at hcount
  omega

theorem registered_iff_no_order_ten :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1.H2 ↔ ¬ OrderTenExists := by
  constructor
  · intro h ⟨m, plane, order⟩
    let := m
    let := plane
    obtain ⟨I, rows, cols, rowPairs, colPairs⟩ :=
      OMA.R_Erdos723_erdos_723_variants_leq_11_R1.incidence_of_order order
        (v := 111) (by decide)
    exact h I rows cols rowPairs colPairs
  · intro no I rows cols rowPairs colPairs
    exact no (ofMatrix I rows cols rowPairs colPairs)

#print axioms registered_iff_no_order_ten

end PlaneTen
