import Spectrum

open SimpleGraph Finset
namespace DyadicDetour
variable {V : Type*} (G : SimpleGraph V)

/-- Closed trails are supplied in cyclic coordinates. The vertices can repeat. -/
theorem trail_insert {n t : ℕ} (hn : 3 ≤ n) (f : Fin n → V)
    (base : Fin n ↪ G.edgeSet) (incoming : ∀ i, f i ∈ (base i).val)
    (outgoing : ∀ i, f i ∈ (base (next i)).val)
    (extra : Fin t ↪ G.edgeSet) (sep : ∀ i j, base i ≠ extra j)
    (incident : ∀ j, ∃ i, f i ∈ (extra j).val) :
    cycleGraph (n+t) ⊑ G.lineGraph := by
  classical
  let owner (j : Fin t) := (incident j).choose
  let Fiber (i : Fin n) := {j : Fin t // owner j = i}
  let cap (k : ℕ) := if h : k < n then Fintype.card (Fiber ⟨k,h⟩) else 0
  have hc (i : Fin n) : cap i.val = Fintype.card (Fiber i) := dif_pos i.isLt
  let enum (i : Fin n) := (Fintype.equivFinOfCardEq (hc i).symm).symm
  let label (i : Fin n) : Fin (cap i.val+1) → G.edgeSet :=
    Fin.cases (base i) (fun j => extra (enum i j).val)
  let e (p : (i : Fin n) × Fin (cap i.val+1)) := label p.1 p.2
  have inj : Function.Injective e := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    revert h
    refine Fin.cases ?_ ?_ u
    · refine Fin.cases ?_ ?_ v
      · intro h
        cases base.injective h
        rfl
      · exact fun a h => (sep i _ h).elim
    · intro a
      refine Fin.cases ?_ ?_ v
      · exact fun h => (sep j _ h.symm).elim
      · intro b h
        have he := extra.injective h
        have hij := ((enum i a).property).symm.trans ((congrArg owner he).trans (enum j b).property)
        cases hij
        have hab := (enum i).injective (Subtype.ext he)
        exact congrArg (fun z : Fin (cap i.val) => (⟨i,z.succ⟩ : (j : Fin n) × Fin (cap j.val+1))) hab
  have mem (i : Fin n) (j : Fin (cap i.val+1)) : f i ∈ (label i j).val := by
    refine Fin.cases (incoming i) (fun a => ?_) j
    have hm := (incident (enum i a).val).choose_spec
    change f (owner _) ∈ _ at hm
    rw [(enum i a).property] at hm
    exact hm
  have cycle := block_cycle (G := G.lineGraph) (fun j => cap j+1) (fun _ => by omega) e inj
      (by
        intro i u hu
        apply lineGraph_adj_iff_exists.mpr
        refine ⟨fun eq => ?_, f i, mem _ _,mem _ _⟩
        have h := congrArg (fun p : (j : Fin n) × Fin (cap j.val+1) => p.2.val) (inj eq)
        change u = u+1 at h
        omega) (by
        intro i
        apply lineGraph_adj_iff_exists.mpr
        refine ⟨fun eq => ?_, f i, mem _ _, outgoing i⟩
        have h := congrArg Sigma.fst (inj eq)
        change i = next i at h
        exact next_next_ne hn i ((congrArg next h.symm).trans h.symm))
  have sum : ∑ i : Fin n, Fintype.card (Fiber i) = t := by
    rw [← Fintype.card_sigma]
    simpa using Fintype.card_congr (Equiv.sigmaFiberEquiv owner)
  have total : blockSum (fun i => cap i + 1) n = n+t := by
    rw [blockSum,← Fin.sum_univ_eq_sum_range]
    simp only [hc,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sum]
    simp [Nat.add_comm]
  rwa [total] at cycle

end DyadicDetour
#print axioms DyadicDetour.trail_insert
