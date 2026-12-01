import OrbitGraph

/-! Erdős–Gyárfás cycles in connected bipartite Cayley graphs of twice odd order. -/

open SimpleGraph Finset
namespace OddOrbits

private theorem same_at_translate {K : Type} [Group K] {G : SimpleGraph K}
    (c : G.Coloring Bool) (conn : G.Connected)
    (translate : ∀ g : K, ∀ ⦃u v⦄, G.Adj u v → G.Adj (g*u) (g*v)) (g u : K) :
    c (g*u) = c u ↔ c g = c 1 := by
  have along {x y : K} (w : G.Walk x y) : c (g*y)=c y ↔ c (g*x)=c x := by
    induction w with
    | nil => rfl
    | cons adj _ ih =>
      refine ih.trans ?_
      have diff := c.valid adj
      have diff' := c.valid (translate g adj)
      exact (show ∀ a b d e : Bool, a ≠ b → d ≠ e → (e=b ↔ d=a) by decide) _ _ _ _ diff diff'
  obtain ⟨w⟩ := conn.preconnected 1 u
  simpa using along w

/-- Every finite connected bipartite graph on a group, invariant under left
translations, whose identity has at least three neighbors, has a dyadic
cycle if the group order is twice an odd number. -/
theorem bipartite_cayley {K : Type} [Group K] [Fintype K] (G : SimpleGraph K) [DecidableRel G.Adj]
    (conn : G.Connected) (c : G.Coloring Bool)
    (translate : ∀ g : K, ∀ ⦃u v⦄, G.Adj u v → G.Adj (g*u) (g*v))
    (deg : 3 ≤ G.degree 1) {m : ℕ} (size : Nat.card K=2*m) (odd : Odd m) :
    ∃ k : ℕ, 2 ≤ k ∧ 25^k ≤ 625*m^4 ∧ cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨y,z,t,hy,hz,ht,yz,yt,zt⟩ := Finset.two_lt_card_iff.mp
    (by rw [card_neighborFinset_eq_degree]; omega : 2 < (G.neighborFinset 1).card)
  have xy := (G.mem_neighborFinset ..).mp hy
  have xz := (G.mem_neighborFinset ..).mp hz
  have xt := (G.mem_neighborFinset ..).mp ht
  let S : Subgroup K := {
    carrier := {g | c g = c 1}
    one_mem' := rfl
    mul_mem' {a b} ha hb := ((same_at_translate c conn translate a b).mpr ha).trans hb
    inv_mem' {a} ha := by
      change c a = c 1 at ha
      exact (same_at_translate c conn translate a⁻¹ a).mp (by simpa using ha.symm) }
  have opp (u : K) (hu : c u ≠ c 1) : c u = c y := by
    exact (show ∀ a b d : Bool, a ≠ d → d ≠ b → a=b by decide) _ _ _ hu (c.valid xy)
  have inS (u : K) (h : c u = c y) : u*y⁻¹ ∈ S :=
    (same_at_translate c conn translate (u*y⁻¹) y).mp (by simpa using h)
  let f (p : Bool × S) : K := if p.1 then p.2.val*y else p.2.val
  have off (a : S) : c (a.val*y) ≠ c 1 := by
    rw [(same_at_translate c conn translate a.val y).mpr a.property]
    exact (c.valid xy).symm
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ h
      cases i <;> cases j
      · exact congrArg (Prod.mk false) (Subtype.ext h)
      · exact (off b ((congrArg c h).symm.trans a.property)).elim
      · exact (off a ((congrArg c h).trans b.property)).elim
      · exact congrArg (Prod.mk true) (Subtype.ext (mul_right_cancel h))
    · intro u
      by_cases hu : c u = c 1
      · exact ⟨⟨false,⟨u,hu⟩⟩,rfl⟩
      · exact ⟨⟨true,⟨u*y⁻¹,inS u (opp u hu)⟩⟩,by simp [f]⟩
  have card : Nat.card S = m := by
    have h := Nat.card_congr (Equiv.ofBijective f bij)
    rw [Nat.card_prod,show Nat.card Bool = 2 by simp, size] at h
    omega
  let a : S := ⟨z*y⁻¹, inS z (opp z (c.valid xz).symm)⟩
  let b : S := ⟨t*y⁻¹, inS t (opp t (c.valid xt).symm)⟩
  have ay : a • y = z := by change z*y⁻¹*y=z; simp
  have by' : b • y = t := by change t*y⁻¹*y=t; simp
  have ha : a⁻¹ ≠ 1 := by
    intro h
    have : a=1 := inv_injective (by simpa using h)
    exact yz (by simpa [this] using ay)
  have hb : b⁻¹ ≠ 1 := by
    intro h
    have : b=1 := inv_injective (by simpa using h)
    exact yt (by simpa [this] using by')
  have ab : a⁻¹ ≠ b⁻¹ := by
    intro h
    rw [inv_injective h] at ay
    exact zt (ay.symm.trans by')
  have final := three_translates (A:=S) G (card ▸ odd) (fun g => translate g.val) (1:K) y
    (by intro a b h; apply Subtype.ext; simpa only [Subgroup.smul_def,smul_eq_mul,mul_one] using h)
    (by intro a b h; exact Subtype.ext (mul_right_cancel h))
    (by intro a b h; apply off b; exact (congrArg c h).symm.trans (by change c (a.val*1) = c 1; rw [mul_one]; exact a.property))
    a⁻¹ b⁻¹ ha hb ab xy (by simpa [ay] using xz) (by simpa [by'] using xt)
  simpa only [card] using final

end OddOrbits
#print axioms OddOrbits.bipartite_cayley
