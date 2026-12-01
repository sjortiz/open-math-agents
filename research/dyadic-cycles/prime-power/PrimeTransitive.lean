import OddParts

/-! Dyadic cycles in bipartite vertex-transitive graphs of order twice a prime power. -/

open SimpleGraph MulAction
namespace OddOrbits

/-- If the maximum degree is less than p, a subgroup of automorphisms of
prime-power order half that of the graph acts regularly on the two parts. -/
theorem transitive_twice_prime_power {A V : Type} [Group A] [Finite A] [Fintype V] [MulAction A V]
    [FaithfulSMul A V] [IsPretransitive A V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring Bool) (conn : G.Connected)
    (pres : ∀ g : A, ∀ ⦃u v⦄, G.Adj u v → G.Adj (g • u) (g • v))
    {p n : ℕ} (prime : p.Prime) (odd : Odd p) (size : Nat.card V=2*p^n)
    (upper : ∀ v, G.degree v < p) (x : V) (deg : 3 ≤ G.degree x) :
    ∃ k : ℕ, 2 ≤ k ∧ 25^k ≤ 625*(p^n)^4 ∧ cycleGraph (2^k) ⊑ G := by
  classical
  let _ : Fact p.Prime := ⟨prime⟩
  have dvd : Nat.card V ∣ Nat.card A := by
    rw [←index_stabilizer_of_transitive A x]
    exact (stabilizer A x).index_dvd_card
  obtain ⟨S,card⟩ := Sylow.exists_subgroup_card_pow_prime (G:=A) p
    ((dvd_mul_left (p^n) 2).trans (size ▸ dvd))
  let _ : FaithfulSMul S V := ⟨fun h => Subtype.ext (eq_of_smul_eq_smul h)⟩
  have keep (s : S) {u v : V} (h : G.Adj u v) : G.Adj (s • u) (s • v) := pres s.val h
  have free := pgroup_free (IsPGroup.of_card card) G conn upper keep
  let _ := (IsPGroup.of_card card).isNilpotent
  have complete := odd_free_bipartite G c conn keep free (card ▸ odd.pow) (card ▸ size) x deg
  simpa only [card] using complete

/-- Intrinsic vertex-transitive statement. In the cubic case every prime at
least five meets the degree condition. -/
theorem vertex_transitive_twice_prime_power {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.Coloring Bool) (conn : G.Connected)
    (trans : ∀ x y : V, ∃ g : G ≃g G, g x=y)
    {p n : ℕ} (prime : p.Prime) (odd : Odd p) (size : Nat.card V=2*p^n)
    (upper : ∀ v, G.degree v < p) (x : V) (deg : 3 ≤ G.degree x) :
    ∃ k : ℕ, 2 ≤ k ∧ 25^k ≤ 625*(p^n)^4 ∧ cycleGraph (2^k) ⊑ G := by
  classical
  let _ : Finite (G ≃g G) := Finite.of_injective (fun g : G ≃g G => (g : V → V)) DFunLike.coe_injective
  let _ : IsPretransitive (G ≃g G) V := ⟨trans⟩
  exact transitive_twice_prime_power (A:= G ≃g G) G c conn
    (fun g _ _ h => g.map_rel_iff.mpr h) prime odd size upper x deg

end OddOrbits
#print axioms OddOrbits.vertex_transitive_twice_prime_power

/-- The cubic bipartite vertex-transitive specialization in catalogue notation. -/
theorem OddOrbits.cubic_vertex_transitive_prime_power {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (cubic : ∀ x, G.degree x = 3) (trans : ∀ x y : V, ∃ g : G ≃g G, g x = y)
    (bip : G.IsBipartite) {p n : ℕ} (prime : p.Prime) (hp : 5 ≤ p)
    (size : Fintype.card V = 2 * p^n) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  let x := Classical.choice conn.nonempty
  obtain ⟨k,lo,_,cycle⟩ := OddOrbits.vertex_transitive_twice_prime_power G
    (G.recolorOfEquiv finTwoEquiv bip.some) conn trans prime (prime.odd_of_ne_two (by omega))
    (by simpa only [Nat.card_eq_fintype_card] using size) (fun v => by rw [cubic]; omega) x
    (cubic x).ge
  exact ⟨k,lo,cycle⟩

#print axioms OddOrbits.cubic_vertex_transitive_prime_power
