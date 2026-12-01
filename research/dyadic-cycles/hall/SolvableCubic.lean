import SolvableRegular

/-! Dyadic cycles in cubic bipartite graphs with a solvable vertex-transitive group. -/

open SimpleGraph MulAction Finset
open OddOrder.Isaacs.Ch03
namespace OddOrbits

/-- Every finite connected cubic bipartite graph on twice an odd number of
vertices admitting a solvable transitive group contains a dyadic cycle. -/
theorem cubic_solvable_transitive {A V : Type} [Group A] [Finite A] [Group.IsSolvable A]
    [Fintype V] [MulAction A V] [FaithfulSMul A V] [IsPretransitive A V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring Bool) (conn : G.Connected)
    (cubic : ∀ z, G.degree z=3)
    (pres : ∀ a : A, ∀ ⦃u v⦄, G.Adj u v → G.Adj (a • u) (a • v))
    {m : ℕ} (oddM : Odd m) (size : Nat.card V=2*m) :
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
  have cop : m.Coprime H.index := by
    by_contra bad
    obtain ⟨p,hp,hm,hi⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have eq : p=2 := by
      by_contra ne
      exact hH.2 p (Nat.mem_primeFactors.mpr ⟨hp,hi,H.index_ne_zero_of_finite⟩) ne
    subst p
    exact (Nat.not_even_iff_odd.mpr oddM) (even_iff_two_dvd.mpr hm)
  have dA : m ∣ Nat.card A := by
    have dv := (stabilizer A x).index_dvd_card
    rw [index_stabilizer_of_transitive,size] at dv
    exact (dvd_mul_left m 2).trans dv
  rw [←H.index_mul_card] at dA
  have dvd := cop.dvd_of_dvd_mul_left dA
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
  have pos : 0 < m := by obtain ⟨i,hi⟩ := oddM; omega
  have cases : Nat.card H=m ∨ Nat.card H=3*m := by
    obtain ⟨t,ht⟩ := dvd
    have small : t≤3 := by
      by_contra! high
      have := Nat.mul_le_mul_left m high
      omega
    interval_cases t
    · have posH := Nat.card_pos (α:=H); simp_all
    · exact Or.inl (by simpa using ht)
    · obtain ⟨a,ha⟩ := odd; omega
    · exact Or.inr (by simpa [Nat.mul_comm] using ht)
  rcases cases with card|card
  · have free (z : V) : Function.Injective (fun g : H => g • z) := by
      let S := stabilizer H z
      let T := stabilizer A z
      let f : S →* T := (H.subtype.comp S.subtype).codRestrict T (fun g => g.property)
      have inj : Function.Injective f := fun a b eq =>
        Subtype.ext (Subtype.ext (congrArg (fun t : T => t.val) eq))
      have dt := Subgroup.card_dvd_of_injective f inj
      have it : T.index=2*m := (index_stabilizer_of_transitive A z).trans size
      have eq := H.index_mul_card.trans T.index_mul_card.symm
      rw [card,it] at eq
      have idx : H.index=2*Nat.card T := by nlinarith
      have d1 := dt.trans (show Nat.card T ∣ H.index from idx ▸ dvd_mul_left _ _)
      have d2 : Nat.card S ∣ m := card ▸ S.card_subgroup_dvd_card
      have one : Nat.card S=1 := Nat.eq_one_of_dvd_coprimes cop d2 d1
      let _ : Subsingleton S := Finite.card_le_one_iff_subsingleton.mp one.le
      intro g h eq
      change g • z=h • z at eq
      have hz : h⁻¹*g ∈ S := by change (h⁻¹*g) • z=z; rw [mul_smul,eq,inv_smul_smul]
      have eq1 := congrArg Subtype.val (Subsingleton.elim (⟨_,hz⟩ : S) 1)
      exact (inv_mul_eq_one.mp eq1).symm
    have done := odd_free_bipartite G c conn keep free odd (card ▸ size) x (cubic x).ge
    simpa only [card] using done
  · exact solvable_edge_regular G c conn cubic keep oddM odd card size xy

end OddOrbits
#print axioms OddOrbits.cubic_solvable_transitive
