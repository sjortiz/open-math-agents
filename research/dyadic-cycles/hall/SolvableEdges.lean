import SolvableCubic

/-! Dyadic cycles in cubic bipartite graphs with a solvable vertex-transitive group. -/

open SimpleGraph MulAction Finset
open OddOrder.Isaacs.Ch03
namespace OddOrbits

/-- Divisibility of the solvable automorphism subgroup order by the number of
edges suffices for a dyadic cycle, including actions transitive on edges. -/
theorem cubic_solvable_edge_divides {A V : Type} [Group A] [Finite A] [Group.IsSolvable A]
    [Fintype V] [MulAction A V] [FaithfulSMul A V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring Bool) (conn : G.Connected)
    (cubic : ∀ z, G.degree z=3)
    (pres : ∀ a : A, ∀ ⦃u v⦄, G.Adj u v → G.Adj (a • u) (a • v))
    {m : ℕ} (oddM : Odd m) (size : Nat.card V=2*m) (divides : 3*m ∣ Nat.card A) :
    ∃ k : ℕ, 2 ≤ k ∧ 25^k ≤ 625*m^4 ∧ cycleGraph (2^k) ⊑ G := by
  classical
  let x := Classical.choice conn.nonempty
  obtain ⟨y,xy⟩ : ∃ y, G.Adj x y := by
    have pos : 0 < (G.neighborFinset x).card := by rw [card_neighborFinset_eq_degree,cubic]; decide
    obtain ⟨y,hy⟩ := Finset.card_pos.mp pos
    exact ⟨y,(G.mem_neighborFinset ..).mp hy⟩
  obtain ⟨H,hH⟩ := hall_E_exists (G:=A) {p : ℕ | p ≠ 2}
  have odd : Odd (Nat.card H) := by
    rw [←Nat.not_even_iff_odd,even_iff_two_dvd]
    intro dvd
    exact hH.1 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd,Nat.card_pos.ne'⟩) rfl
  have oddE : Odd (3*m) := (by decide : Odd 3).mul oddM
  have cop : (3*m).Coprime H.index := by
    by_contra bad
    obtain ⟨p,hp,hm,hi⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have eq : p=2 := by
      by_contra ne
      exact hH.2 p (Nat.mem_primeFactors.mpr ⟨hp,hi,H.index_ne_zero_of_finite⟩) ne
    subst p
    exact (Nat.not_even_iff_odd.mpr oddE) (even_iff_two_dvd.mpr hm)
  rw [←H.index_mul_card] at divides
  have dvd := cop.dvd_of_dvd_mul_left divides
  let _ : FaithfulSMul H V := ⟨fun h => Subtype.ext (eq_of_smul_eq_smul (M:=A) h)⟩
  have keep (g : H) {u v : V} (h : G.Adj u v) := pres g.val h
  have co := odd_preserves_parts G c conn keep odd
  have sep (g h : H) : g • x ≠ h • y := fun e =>
    c.valid xy ((co g x).symm.trans ((congrArg c e).trans (co h y)))
  let e (g : H) : G.edgeSet := ⟨s(g • x,g • y),keep g xy⟩
  have ei : Function.Injective e := by
    intro a b eq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val eq) with ⟨hx,hy⟩|⟨hx,_⟩
    · exact edge_free_odd odd G conn (fun z => (cubic z).le) keep xy (Prod.ext hx hy)
    · exact (sep a b hx).elim
  have upper := Nat.card_le_card_of_injective e ei
  have sum := G.sum_degrees_eq_twice_card_edges
  simp only [cubic,sum_const,card_univ,nsmul_eq_mul] at sum
  rw [←Nat.card_eq_fintype_card,size] at sum
  rw [Nat.card_eq_fintype_card (α:=G.edgeSet),card_edgeSet] at upper
  have upperH : Nat.card H ≤ 3*m := by nlinarith
  have card : Nat.card H=3*m := Nat.le_antisymm upperH (Nat.le_of_dvd Nat.card_pos dvd)
  exact solvable_edge_regular G c conn cubic keep oddM odd card size xy

/-- Unordered edges are in a single orbit under the graph automorphism group. -/
def HasEdgeTransitivity {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ x y u v : V, G.Adj x y → G.Adj u v →
    ∃ g : G ≃g G, (g x=u ∧ g y=v) ∨ (g x=v ∧ g y=u)

private theorem edge_dvd {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (edgeTrans : HasEdgeTransitivity G) (x y : V) (xy : G.Adj x y) :
    Nat.card G.edgeSet ∣ Nat.card (G ≃g G) := by
  classical
  let A := G ≃g G
  let _ : MulAction A G.edgeSet :=
    { smul := fun g e => g.lineGraph e
      one_smul := by rintro ⟨⟨⟨u,v⟩⟩,uv⟩; rfl
      mul_smul := by rintro a b ⟨⟨⟨u,v⟩⟩,uv⟩; rfl }
  let _ : IsPretransitive A G.edgeSet := ⟨by
    rintro ⟨⟨⟨a,b⟩⟩,ab⟩ ⟨⟨⟨u,v⟩⟩,uv⟩
    obtain ⟨g,hit⟩ := edgeTrans a b u v ab uv
    refine ⟨g,Subtype.ext ?_⟩
    change s(g a,g b)=s(u,v)
    exact Sym2.eq_iff.mpr hit⟩
  let e : G.edgeSet := ⟨s(x,y),xy⟩
  rw [←index_stabilizer_of_transitive A e]
  exact (stabilizer A e).index_dvd_card

/-- The full automorphism group may be transitive either on vertices or on
unoriented edges. Semisymmetric graphs are included. -/
theorem cubic_solvable_vertex_or_edge {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Group.IsSolvable (G ≃g G)] (conn : G.Connected)
    (cubic : ∀ x, G.degree x=3) (bip : G.IsBipartite)
    (transitive : (∀ x y : V, ∃ g : G ≃g G, g x=y) ∨ HasEdgeTransitivity G)
    {m : ℕ} (odd : Odd m) (size : Fintype.card V=2*m) :
    ∃ k : ℕ, 2 ≤ k ∧ 25^k ≤ 625*m^4 ∧ cycleGraph (2^k) ⊑ G := by
  classical
  let A := G ≃g G
  let _ : Finite A := Finite.of_injective (fun g : G ≃g G => (g : V → V)) DFunLike.coe_injective
  let c := G.recolorOfEquiv finTwoEquiv bip.some
  have keep (g : A) {u v : V} (h : G.Adj u v) : G.Adj (g • u) (g • v) := g.map_rel_iff.mpr h
  have sv : Nat.card V=2*m := by simpa only [Nat.card_eq_fintype_card] using size
  rcases transitive with vt|et
  · let _ : IsPretransitive A V := ⟨vt⟩
    exact cubic_solvable_transitive G c conn cubic keep odd sv
  · let x := Classical.choice conn.nonempty
    obtain ⟨y,xy⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [cubic]; decide)
    have cardE : Nat.card G.edgeSet=3*m := by
      have sum := G.sum_degrees_eq_twice_card_edges
      simp only [cubic,sum_const,card_univ,nsmul_eq_mul,size] at sum
      rw [Nat.card_eq_fintype_card,card_edgeSet]
      norm_num at sum ⊢
      omega
    have dvd := edge_dvd G et x y xy
    rw [cardE] at dvd
    exact cubic_solvable_edge_divides G c conn cubic keep odd sv dvd

end OddOrbits
#print axioms OddOrbits.cubic_solvable_edge_divides
#print axioms OddOrbits.cubic_solvable_vertex_or_edge
#print axioms OddOrder.Isaacs.Ch03.hall_E_exists
