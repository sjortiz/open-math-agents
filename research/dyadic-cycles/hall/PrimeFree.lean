import OrbitGraph

/-! A prime group action of prime larger than all degrees acts freely on a connected graph. -/

open SimpleGraph MulAction
namespace OddOrbits

/-- For a faithful action of a finite p-group, a vertex stabilizer spreads
across a connected graph whenever every degree is strictly smaller than p. -/
theorem pgroup_free {A V : Type} [Group A] [Finite A] [Fintype V] [MulAction A V]
    [FaithfulSMul A V] {p : ℕ} [Fact p.Prime] (pgroup : IsPGroup p A)
    (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (deg : ∀ v, G.degree v < p)
    (pres : ∀ g : A, ∀ ⦃u v⦄, G.Adj u v → G.Adj (g • u) (g • v)) (x : V) :
    Function.Injective (fun g : A => g • x) := by
  classical
  let S := stabilizer A x
  have step {s t : V} (h : G.Adj s t) (fix : ∀ g : S, g • s = s) :
      ∀ g : S, g • t = t := by
    let f (y : orbit S t) : G.neighborSet s :=
      ⟨y.val, by
        obtain ⟨g,hg⟩ := y.property
        rw [←hg,← fix g]
        exact pres g.val h⟩
    have bound := Nat.card_le_card_of_injective f (fun a b e => Subtype.ext (congrArg (fun z : G.neighborSet s => z.val) e))
    rw [Nat.card_eq_fintype_card (α := G.neighborSet s),card_neighborSet_eq_degree] at bound
    obtain ⟨m,size⟩ := (pgroup.to_subgroup S).card_orbit t
    have small := deg s
    have zero : m=0 := by
      by_contra! pos
      have := Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos (by omega : 1 ≤ m)
      rw [pow_one] at this
      omega
    rw [zero,pow_zero,Nat.card_eq_fintype_card] at size
    exact mem_fixedPoints_iff_card_orbit_eq_one.mpr size
  have all (v : V) (g : S) : g • v = v := by
    obtain ⟨w⟩ := conn.preconnected x v
    have go {u v : V} (q : G.Walk u v) (hu : ∀ g : S, g • u = u) : ∀ g : S, g • v=v := by
      induction q with
      | nil => exact hu
      | cons e q ih => exact ih (step e hu)
    exact go w (fun h => h.property) g
  intro g h e
  change g • x = h • x at e
  have hs : h⁻¹*g ∈ S := by
    change (h⁻¹*g) • x=x
    rw [mul_smul,e,inv_smul_smul]
  have eq : h⁻¹*g=1 := eq_of_smul_eq_smul fun v => by
    rw [one_smul]
    exact all v ⟨_,hs⟩
  exact (inv_mul_eq_one.mp eq).symm

end OddOrbits
#print axioms OddOrbits.pgroup_free
