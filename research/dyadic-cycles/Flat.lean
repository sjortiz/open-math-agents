import HamiltonDyadic

open SimpleGraph
namespace DyadicHamilton
universe u
variable {V : Type u}

def advance {m : ℕ} : V ⊕ Fin m → V ⊕ Fin (m+1)
  | .inl x => .inl x
  | .inr j => .inr j.succ

private def stepEquiv (m : ℕ) : Option (V ⊕ Fin m) ≃ V ⊕ Fin (m+1) where
  toFun
    | none => .inr 0
    | some x => advance x
  invFun
    | .inl a => some (.inl a)
    | .inr j => Fin.cases none (fun i => some (.inr i)) j
  left_inv := by rintro (_ | (v|j)) <;> rfl
  right_inv := by
    rintro (x|j)
    · rfl
    · exact Fin.cases rfl (fun _ => rfl) j

def flatMap (G : SimpleGraph V) (r : V) (m : ℕ) : (ear G r m).U ≃ V ⊕ Fin m :=
  match m with
  | 0 => (Equiv.sumEmpty V (Fin 0)).symm
  | m+1 => (flatMap G r m).optionCongr.trans (stepEquiv m)

def flatTip (r : V) (m : ℕ) : V ⊕ Fin m :=
  match m with
  | 0 => .inl r
  | _+1 => .inr 0

@[simp] theorem flatMap_old (G : SimpleGraph V) (r v : V) (m : ℕ) :
    flatMap G r m ((ear G r m).old v) = .inl v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change advance (flatMap G r m ((ear G r m).old v)) = _
    rw [ih]
    rfl

@[simp] theorem flatMap_tip (G : SimpleGraph V) (r : V) (m : ℕ) :
    flatMap G r m (ear G r m).tip = flatTip r m := by cases m <;> rfl

def flatAdj (G : SimpleGraph V) (r : V) (m : ℕ) : V ⊕ Fin m → V ⊕ Fin m → Prop
  | .inl a,.inl b => G.Adj a b
  | .inl a,.inr j | .inr j,.inl a => a = r ∧ j.val+1=m
  | .inr i,.inr j => i.val+1=j.val ∨ j.val+1=i.val

def flatEar (G : SimpleGraph V) (r : V) (m : ℕ) : SimpleGraph (V ⊕ Fin m) where
  Adj := flatAdj G r m
  symm := ⟨by rintro (a|a) (b|b) h <;> try exact h
              · exact h.symm
              · exact Or.symm h⟩
  loopless := ⟨by rintro (a|a)
                  · exact G.loopless.irrefl _
                  · change ¬ (_ ∨ _); omega⟩

private theorem advance_adj (G : SimpleGraph V) (r : V) {m} (x y : V ⊕ Fin m) :
    flatAdj G r (m+1) (advance x) (advance y) ↔ flatAdj G r m x y := by
  cases x <;> cases y <;> simp [advance,flatAdj,Fin.val_succ]

private theorem zero_advance (G : SimpleGraph V) (r : V) {m} (x : V ⊕ Fin m) :
    flatAdj G r (m+1) (.inr 0) (advance x) ↔ x = flatTip r m := by
  cases m with
  | zero =>
    cases x with
    | inl x => simp [flatAdj,advance,flatTip]
    | inr j => exact j.elim0
  | succ m =>
    cases x with
    | inl x => simp [advance,flatAdj,flatTip]
    | inr j =>
      change (0+1 = j.val+1 ∨ j.val+1+1 = 0) ↔ (Sum.inr j : V ⊕ Fin (m+1)) = .inr 0
      rw [Sum.inr.injEq,Fin.ext_iff]
      change _ ↔ j.val=0
      omega

theorem flatMap_adj (G : SimpleGraph V) (r : V) (m : ℕ) (x y : (ear G r m).U) :
    (flatEar G r m).Adj (flatMap G r m x) (flatMap G r m y) ↔ (ear G r m).graph.Adj x y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Option (ear G r m).U at x y
    cases x with
    | none =>
      cases y with
      | none => exact iff_of_false (fun h => h.ne rfl) (fun h => h.ne rfl)
      | some v =>
        change flatAdj G r (m+1) (.inr 0) (advance (flatMap G r m v)) ↔ v = _
        rw [zero_advance,← flatMap_tip G r m,Equiv.apply_eq_iff_eq]
    | some u =>
      cases y with
      | none =>
        rw [adj_comm]
        change flatAdj G r (m+1) (.inr 0) (advance (flatMap G r m u)) ↔ u = _
        rw [zero_advance,← flatMap_tip G r m,Equiv.apply_eq_iff_eq]
      | some v =>
        change flatAdj G r (m+1) (advance (flatMap G r m u)) (advance (flatMap G r m v)) ↔ _
        rw [advance_adj]
        exact ih u v

def flatGadget (G : SimpleGraph V) (s t : V) (m : ℕ) : SimpleGraph (Point G ⊕ Fin m) :=
  flatEar (sub G) (old G s) m ⊔ edge (flatTip (old G s) m) (.inl (old G t))

def flatIso (G : SimpleGraph V) (s t : V) (m : ℕ) : gadget G s t m ≃g flatGadget G s t m where
  toEquiv := flatMap (sub G) (old G s) m
  map_rel_iff' := by
    intro x y
    let H := sub G
    let r := old G s
    change (ear H r m).U at x y
    let e := flatMap H r m
    change (flatEar H r m ⊔ edge (flatTip r m) (.inl (old G t))).Adj (e x) (e y) ↔
      ((ear H r m).graph ⊔ edge (ear H r m).tip ((ear H r m).old (old G t))).Adj x y
    apply or_congr (flatMap_adj H r m x y)
    rw [edge_adj,edge_adj,← flatMap_tip H r m,← flatMap_old H r (old G t) m]
    simp only [e,Equiv.apply_eq_iff_eq]
    exact and_congr_right (fun _ => not_congr e.injective.eq_iff)

private theorem map_cycle {T W : Type*} {H : SimpleGraph T} {K : SimpleGraph W}
    (e : H ≃g K) {l} : HasCycleLength H l → HasCycleLength K l := by
  rintro ⟨v,c,hc,rfl⟩
  exact ⟨e v,c.map e.toHom,hc.map e.injective,Walk.length_map ..⟩

theorem flat_hamilton_iff_dyadic [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s t : V) :
    (∃ p : G.Walk s t, p.IsHamiltonian) ↔
    ∃ k ≥ 2, HasCycleLength (flatGadget G s t (padding (Fintype.card V))) (2^k) := by
  rw [hamilton_iff_dyadic]
  exact exists_congr fun _ => and_congr_right fun _ =>
    ⟨map_cycle (flatIso G s t _), map_cycle (flatIso G s t _).symm⟩

end DyadicHamilton
#print axioms DyadicHamilton.flat_hamilton_iff_dyadic
