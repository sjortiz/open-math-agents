import CliqueCoverSubdivision

/-! Exact cover by triples as an exact clique-transversal threshold in triangle-free graphs. -/

namespace CliqueCoverSubdivision

open SimpleGraph Finset

variable {C R : Type*} [Fintype C] [LinearOrder C] [DecidableEq R]
variable (row : C → Fin 3 → R)

/-- A conflict joins two different columns sharing an element. Each unordered pair occurs once. -/
abbrev Conflict := {z : C × C // z.1 < z.2 ∧ ∃ i j, row z.1 i = row z.2 j}

def conflictSubdivision : SimpleGraph (Point C (Conflict row)) :=
  graph (fun e : Conflict row => e.val.1) (fun e : Conflict row => e.val.2)

omit [Fintype C] [DecidableEq R] in
theorem conflict_triangle_free : (conflictSubdivision row).CliqueFree 3 :=
  triangle_free _ _ (fun e => e.property.1.ne)

private abbrev slots (s : Finset C) := fun z : s × Fin 3 => row z.1.val z.2

omit [LinearOrder C] [DecidableEq R] in
/-- Selecting columns that cover each row exactly once is equivalent to a
bijection from their individual slots to rows. -/
theorem exactCover_iff_selected_bijection :
    (∃ chosen : Set C, ∀ r, ∃! z : C × Fin 3, z.1 ∈ chosen ∧ row z.1 z.2 = r) ↔
      ∃ s : Finset C, Function.Bijective (slots row s) := by
  classical
  constructor
  · rintro ⟨chosen, h⟩
    let s := Finset.univ.filter (fun c => c ∈ chosen)
    have mem (c) : c ∈ s ↔ c ∈ chosen := by simp [s]
    refine ⟨s, ?_, ?_⟩
    · rintro ⟨c,i⟩ ⟨d,j⟩ he
      have pair : (c.val,i) = (d.val,j) := (h (row d.val j)).unique
        ⟨(mem _).mp c.property, he⟩ ⟨(mem _).mp d.property, rfl⟩
      exact Prod.ext (Subtype.ext (congrArg Prod.fst pair)) (congrArg (fun z : C × Fin 3 => z.2) pair)
    · intro r
      obtain ⟨⟨c,i⟩, ⟨hc, hi⟩, _⟩ := h r
      exact ⟨(⟨c, (mem _).mpr hc⟩, i), hi⟩
  · rintro ⟨s, hinj, hsurj⟩
    refine ⟨(s : Set C), ?_⟩
    intro r
    obtain ⟨⟨c,i⟩, he⟩ := hsurj r
    refine ⟨(c.val,i), ⟨c.property, he⟩, ?_⟩
    rintro ⟨d,j⟩ ⟨hd, hj⟩
    have eq := hinj (a₁ := (⟨d,hd⟩,j)) (a₂ := (c,i)) (hj.trans he.symm)
    exact congrArg (fun z : s × Fin 3 => (z.1.val,z.2)) eq

omit [Fintype C] [DecidableEq R] in
private theorem slots_injective_iff (s : Finset C) (hrow : ∀ c, Function.Injective (row c)) :
    Function.Injective (slots row s) ↔
      ∀ e : Conflict row, e.val.1 ∉ s ∨ e.val.2 ∉ s := by
  classical
  constructor
  · intro hinj e
    by_contra! h
    obtain ⟨i,j,he⟩ := e.property.2
    have eq := hinj (a₁ := (⟨e.val.1,h.1⟩,i)) (a₂ := (⟨e.val.2,h.2⟩,j)) he
    exact e.property.1.ne (congrArg (fun z : s × Fin 3 => z.1.val) eq)
  · rintro hc ⟨c,i⟩ ⟨d,j⟩ he
    change row c.val i = row d.val j at he
    have cd : c = d := by
      apply Subtype.ext
      rcases lt_trichotomy c.val d.val with h|h|h
      · have bound := hc ⟨(c.val,d.val),h,i,j,he⟩
        exact False.elim (bound.elim (fun f => f c.property) (fun f => f d.property))
      · exact h
      · have bound := hc ⟨(d.val,c.val),h,j,i,he.symm⟩
        exact False.elim (bound.elim (fun f => f d.property) (fun f => f c.property))
    subst d
    exact Prod.ext rfl (hrow c.val he)

/-- The exact-cover question on 3q elements is the clique-transversal threshold
of an explicitly specified triangle-free graph. -/
theorem exactCover_iff_clique_threshold [Fintype R] (q : ℕ)
    (size : Fintype.card R = q * 3) (enough : q ≤ Fintype.card C)
    (distinct : ∀ c, Function.Injective (row c)) :
    (∃ chosen : Set C, ∀ r, ∃! z : C × Fin 3, z.1 ∈ chosen ∧ row z.1 z.2 = r) ↔
      (conflictSubdivision row).cliqueTransversalNumber ≤
        (Fintype.card C - q) + Fintype.card (Conflict row) := by
  classical
  rw [exactCover_iff_selected_bijection, conflictSubdivision, clique_threshold_iff _ _
    (fun e : Conflict row => e.property.1.ne)]
  constructor
  · rintro ⟨s, bij⟩
    have hs := Fintype.card_congr (Equiv.ofBijective _ bij)
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, size] at hs
    refine ⟨sᶜ, ?_, ?_⟩
    · simpa using (slots_injective_iff row s distinct).mp bij.1
    · simp only [Finset.card_compl]
      omega
  · rintro ⟨A, cover, hA⟩
    have inj : Function.Injective (slots row Aᶜ) :=
      (slots_injective_iff row Aᶜ distinct).mpr (by simpa using cover)
    have le := Fintype.card_le_of_injective _ inj
    have hl := Finset.card_le_univ A
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, size, Finset.card_compl] at le
    refine ⟨Aᶜ, (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, ?_⟩⟩
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, size, Finset.card_compl]
    omega

#print axioms conflict_triangle_free
#print axioms exactCover_iff_clique_threshold

end CliqueCoverSubdivision
