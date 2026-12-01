import PrimeThree
import PrimeTransitive

/-! Cubic bipartite graphs of twice odd prime-power order under edge or vertex transitivity. -/

open SimpleGraph MulAction Finset
namespace OddOrbits

/-- Unordered edges are in a single orbit under the graph automorphism group. -/
def EdgeTransitive {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ x y u v : V, G.Adj x y → G.Adj u v →
    ∃ g : G ≃g G, (g x=u ∧ g y=v) ∨ (g x=v ∧ g y=u)

private theorem edge_dvd {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (edgeTrans : EdgeTransitive G) (x y : V) (xy : G.Adj x y) :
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

/-- Quantitative conclusion for all odd primes.  The hypotheses permit graphs
whose automorphism group is transitive on vertices or on unoriented edges. -/
theorem cubic_bipartite_prime_power {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (conn : G.Connected) (cubic : ∀ x, G.degree x=3)
    (bip : G.IsBipartite)
    (transitive : (∀ x y : V, ∃ g : G ≃g G, g x=y) ∨ EdgeTransitive G)
    {p n : ℕ} (prime : p.Prime) (odd : Odd p) (size : Fintype.card V=2*p^n) :
    ∃ k : ℕ, 2 ≤ k ∧ 25^k ≤ 625*(p^n)^4 ∧ cycleGraph (2^k) ⊑ G := by
  classical
  let A := G ≃g G
  let _ : Finite A := Finite.of_injective (fun g : G ≃g G => (g : V → V)) DFunLike.coe_injective
  let _ : Fact p.Prime := ⟨prime⟩
  let x := Classical.choice conn.nonempty
  let c := G.recolorOfEquiv finTwoEquiv bip.some
  have sv : Nat.card V=2*p^n := by simpa only [Nat.card_eq_fintype_card] using size
  have p3 : 3 ≤ p := by have := prime.two_le; obtain ⟨a,ha⟩ := odd; omega
  rcases transitive with vt|et
  · by_cases eq : p=3
    · subst p; exact cubic_bipartite_three_power G conn cubic vt bip size
    · exact vertex_transitive_twice_prime_power G c conn vt prime odd sv
        (fun v => by rw [cubic]; omega) x (cubic x).ge
  · obtain ⟨y,xy⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [cubic]; decide)
    have cardE : Nat.card G.edgeSet=3*p^n := by
      have sum := G.sum_degrees_eq_twice_card_edges
      simp only [cubic,sum_const,card_univ,nsmul_eq_mul,size] at sum
      rw [Nat.card_eq_fintype_card,card_edgeSet]
      norm_num at sum ⊢
      omega
    have dvd := edge_dvd G et x y xy
    rw [cardE] at dvd
    by_cases eq : p=3
    · subst p
      have big : 3^(n+1) ∣ Nat.card A := by simpa only [pow_succ,Nat.mul_comm (3^n) 3] using dvd
      obtain ⟨P,card⟩ := Sylow.exists_subgroup_card_pow_prime (G:=A) 3 big
      let _ : FaithfulSMul P V := ⟨fun h => Subtype.ext (eq_of_smul_eq_smul h)⟩
      have hn : 1 ≤ n := by
        by_contra! h
        have z : n=0 := by omega
        rw [z,pow_zero,mul_one] at size
        have dg := G.degree_lt_card_verts x
        rw [cubic,size] at dg
        omega
      exact edge_regular_three G conn c cubic (fun g _ _ h => g.val.map_rel_iff.mpr h) hn card sv xy
    · obtain ⟨P,card⟩ := Sylow.exists_subgroup_card_pow_prime (G:=A) p ((dvd_mul_left (p^n) 3).trans dvd)
      let _ : FaithfulSMul P V := ⟨fun h => Subtype.ext (eq_of_smul_eq_smul h)⟩
      have keep (g : P) {u v : V} (e : G.Adj u v) : G.Adj (g • u) (g • v) := g.val.map_rel_iff.mpr e
      have pg := IsPGroup.of_card card
      have free := pgroup_free pg G conn (fun v => by rw [cubic]; omega) keep
      let _ := pg.isNilpotent
      have done := odd_free_bipartite G c conn keep free (card ▸ odd.pow) (card ▸ sv) x (cubic x).ge
      simpa only [card] using done

end OddOrbits
#print axioms OddOrbits.cubic_bipartite_prime_power
