import OddParts
import TwoStabilizers

/-! In a cubic connected graph a three-group has trivial oriented-edge stabilizers. -/

open SimpleGraph MulAction Finset
namespace OddOrbits

theorem edge_free_three {A V : Type} [Group A] [Finite A] [Fintype V] [MulAction A V]
    [FaithfulSMul A V] (pgroup : IsPGroup 3 A) (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (deg : ∀ v, G.degree v ≤ 3)
    (pres : ∀ g : A, ∀ ⦃u v⦄, G.Adj u v → G.Adj (g • u) (g • v))
    {x y : V} (edge : G.Adj x y) :
    Function.Injective (fun g : A => (g • x, g • y)) := by
  classical
  let S := stabilizer A x ⊓ stabilizer A y
  let fixed (v : V) := ∀ g : S, g • v=v
  have step {u v z : V} (uv : G.Adj u v) (vz : G.Adj v z) (fu : fixed u) (fv : fixed v) : fixed z := by
    by_cases same : z=u
    · exact same ▸ fu
    let N := (G.neighborFinset v).erase u
    let f (w : orbit S z) : N := ⟨w.val, by
      obtain ⟨g,hg⟩ := w.property
      apply Finset.mem_erase.mpr
      constructor
      · intro eq
        exact same ((MulAction.injective g) (hg.trans (eq.trans (fu g).symm)))
      · apply (G.mem_neighborFinset ..).mpr
        rw [←hg,←fv g]
        exact pres g.val vz⟩
    have bound := Nat.card_le_card_of_injective f (fun a b e =>
      Subtype.ext (congrArg (fun z : N => z.val) e))
    have ne : u ∈ G.neighborFinset v := (G.mem_neighborFinset ..).mpr uv.symm
    have card : Nat.card N < 3 := by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_erase_of_mem ne,card_neighborFinset_eq_degree]
      have := deg v
      omega
    obtain ⟨m,order⟩ := (pgroup.to_subgroup S).card_orbit z
    have zero : m=0 := by
      by_contra! pos
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ m)
      rw [pow_one] at this
      omega
    rw [zero,pow_zero,Nat.card_eq_fintype_card] at order
    exact mem_fixedPoints_iff_card_orbit_eq_one.mpr order
  let good (v : V) := fixed v ∧ ∃ u, G.Adj u v ∧ fixed u
  have base : good x := ⟨fun g => g.property.1,y,edge.symm, fun g => g.property.2⟩
  have propagate {u v : V} (e : G.Adj u v) (h : good u) : good v := by
    obtain ⟨fu,w,wu,fw⟩ := h
    exact ⟨step wu e fw fu,u,e,fu⟩
  have all (v : V) : fixed v := by
    obtain ⟨w⟩ := conn.preconnected x v
    have go {a b : V} (q : G.Walk a b) (h : good a) : good b := by
      induction q with
      | nil => exact h
      | cons e q ih => exact ih (propagate e h)
    exact (go w base).1
  intro g h e
  have ex : g • x=h • x := congrArg Prod.fst e
  have ey : g • y=h • y := congrArg Prod.snd e
  have hs : h⁻¹*g ∈ S := ⟨by change (h⁻¹*g) • x=x; rw [mul_smul,ex,inv_smul_smul],
      by change (h⁻¹*g) • y=y; rw [mul_smul,ey,inv_smul_smul]⟩
  have eq : h⁻¹*g=1 := eq_of_smul_eq_smul fun v => by
    rw [one_smul]
    exact all v ⟨_,hs⟩
  exact (inv_mul_eq_one.mp eq).symm

end OddOrbits
#print axioms OddOrbits.edge_free_three
