import PrimeFree

/-! Free odd-order actions on two color classes of a connected bipartite graph. -/

open SimpleGraph Finset
namespace OddOrbits

private theorem color_shift {A V : Type} [Group A] [MulAction A V] (G : SimpleGraph V)
    (c : G.Coloring Bool) (conn : G.Connected)
    (pres : ∀ g : A, ∀ ⦃u v⦄, G.Adj u v → G.Adj (g • u) (g • v)) (g : A) (x y : V) :
    c (g • x)=c x ↔ c (g • y)=c y := by
  obtain ⟨w⟩ := conn.preconnected x y
  induction w with
  | nil => rfl
  | cons adj _ ih =>
    refine Iff.trans ?_ ih
    exact (show ∀ a b d e : Bool, a ≠ b → d ≠ e → (d=a ↔ e=b) by decide)
      _ _ _ _ (c.valid adj) (c.valid (pres g adj))

/-- An odd group acting by graph automorphisms preserves both parts individually. -/
theorem odd_preserves_parts {A V : Type} [Group A] [Finite A] [MulAction A V] (G : SimpleGraph V)
    (c : G.Coloring Bool) (conn : G.Connected)
    (pres : ∀ g : A, ∀ ⦃u v⦄, G.Adj u v → G.Adj (g • u) (g • v))
    (odd : Odd (Nat.card A)) (g : A) (x : V) : c (g • x)=c x := by
  obtain ⟨m,size⟩ := odd
  let h := g^(m+1)
  have sq : h*h = g := by
    rw [show h*h = g^((m+1)+(m+1)) by simp [h,pow_add]]
    rw [show (m+1)+(m+1)=Nat.card A + 1 by omega,pow_succ,pow_card_eq_one',one_mul]
  have sh := color_shift G c conn pres h x (h • x)
  have tri : ∀ a b d : Bool, (b=a ↔ d=b) → d=a := by decide
  rw [←sq,mul_smul]
  exact tri _ _ _ sh

/-- With exactly twice the group order in vertices, the free odd action is
regular on each bipartition class. A single vertex of degree three suffices. -/
theorem odd_free_bipartite {A V : Type} [Group A] [Finite A] [Group.IsSolvable A] [Fintype V] [MulAction A V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring Bool) (conn : G.Connected)
    (pres : ∀ g : A, ∀ ⦃u v⦄, G.Adj u v → G.Adj (g • u) (g • v))
    (free : ∀ x : V, Function.Injective (fun g : A => g • x))
    (odd : Odd (Nat.card A)) (size : Nat.card V = 2 * Nat.card A) (x : V) (deg : 3 ≤ G.degree x) :
    ∃ k : ℕ, 2 ≤ k ∧ 25^k ≤ 625*(Nat.card A)^4 ∧ cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨y,z,t,hy,hz,ht,yz,yt,zt⟩ := Finset.two_lt_card_iff.mp
    (by rw [card_neighborFinset_eq_degree]; omega : 2 < (G.neighborFinset x).card)
  have xy := (G.mem_neighborFinset ..).mp hy
  have xz := (G.mem_neighborFinset ..).mp hz
  have xt := (G.mem_neighborFinset ..).mp ht
  have colors := odd_preserves_parts G c conn pres odd
  have diff (g h : A) : g • x ≠ h • y := by
    intro eq
    exact c.valid xy ((colors g x).symm.trans ((congrArg c eq).trans (colors h y)))
  let f (q : Bool × A) : V := if q.1 then q.2 • y else q.2 • x
  have inj : Function.Injective f := by
    rintro ⟨i,g⟩ ⟨j,h⟩ eq
    cases i <;> cases j
    · exact congrArg (Prod.mk false) (free x eq)
    · exact (diff _ _ eq).elim
    · exact (diff _ _ eq.symm).elim
    · exact congrArg (Prod.mk true) (free y eq)
  have onto := (inj.bijective_of_nat_card_le (by rw [size,Nat.card_prod]; simp)).2
  have exists_shift (u : V) (edge : G.Adj x u) : ∃ g : A, g • y=u := by
    obtain ⟨⟨i,g⟩,eq⟩ := onto u
    cases i
    · exact (c.valid edge ((colors g x).symm.trans (congrArg c eq))).elim
    · exact ⟨g,eq⟩
  obtain ⟨a,ha⟩ := exists_shift z xz
  obtain ⟨b,hb⟩ := exists_shift t xt
  apply three_translates G odd pres x y (free x) (free y) diff a⁻¹ b⁻¹ _ _ _ xy
    (by simpa [ha] using xz) (by simpa [hb] using xt)
  · rintro e
    have h : a=1 := inv_injective (by simpa using e)
    exact yz (by simpa [h] using ha)
  · rintro e
    have h : b=1 := inv_injective (by simpa using e)
    exact yt (by simpa [h] using hb)
  · intro e
    rw [inv_injective e] at ha
    exact zt (ha.symm.trans hb)

end OddOrbits
#print axioms OddOrbits.odd_free_bipartite
