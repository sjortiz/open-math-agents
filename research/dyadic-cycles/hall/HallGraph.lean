import OddParts
import OddOrder.Isaacs.Ch03_SplitExtensions.Basic

/-! Hall subgroups and dyadic cycles under transitive solvable graph actions. -/

open SimpleGraph MulAction
namespace OddOrbits

/-- A group acts freely if all of its prime divisors exceed each local orbit size. -/
private theorem prime_local_free {A V : Type} [Group A] [Finite A] [Fintype V] [MulAction A V]
    [FaithfulSMul A V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (localSize : ∀ {u v}, G.Adj u v → ∀ p, p.Prime → p ∣ Nat.card A → Nat.card (orbit (stabilizer A u) v) < p)
    (x : V) :
    Function.Injective (fun g : A => g • x) := by
  classical
  let S := stabilizer A x
  have step {s t : V} (h : G.Adj s t) (fix : ∀ g : S, g • s = s) :
      ∀ g : S, g • t = t := by
    let f (y : orbit S t) : orbit (stabilizer A s) t :=
      ⟨y.val, by
        obtain ⟨g,hg⟩ := y.property
        exact ⟨⟨g.val,fix g⟩,hg⟩⟩
    have bound := Nat.card_le_card_of_injective f (fun a b e =>
      Subtype.ext (congrArg (fun z : orbit (stabilizer A s) t => z.val) e))
    have dvd : Nat.card (orbit S t) ∣ Nat.card S := by
      rw [Nat.card_coe_set_eq, ←index_stabilizer S t]
      exact (stabilizer S t).index_dvd_card
    have size : Nat.card (orbit S t) = 1 := by
      by_contra bad
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd bad
      let _ : Nonempty (orbit S t) := ⟨⟨t,mem_orbit_self t⟩⟩
      have pos : 0 < Nat.card (orbit S t) := Nat.card_pos
      have low := Nat.le_of_dvd pos hd
      have high := bound.trans_lt (localSize h p hp (hd.trans (dvd.trans S.card_subgroup_dvd_card)))
      omega
    rw [Nat.card_eq_fintype_card] at size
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



/-- A solvable vertex-transitive automorphism group supplies a semiregular
Hall subgroup whenever prime divisors of the half-order exceed each local orbit. -/
theorem hall_local {A V : Type} [Group A] [Finite A] [Group.IsSolvable A]
    [Fintype V] [MulAction A V] [FaithfulSMul A V] [IsPretransitive A V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring Bool) (conn : G.Connected)
    (pres : ∀ g : A, ∀ ⦃u v⦄, G.Adj u v → G.Adj (g • u) (g • v))
    {m : ℕ} (odd : Odd m) (size : Nat.card V = 2*m)
    (localSize : ∀ {u v}, G.Adj u v → ∀ p, p.Prime → p ∣ m →
      Nat.card (orbit (stabilizer A u) v) < p)
    (x : V) (deg : 3 ≤ G.degree x) :
    ∃ k : ℕ, 2 ≤ k ∧ 25^k ≤ 625*m^4 ∧ cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨H,hH⟩ := OddOrder.Isaacs.Ch03.hall_E_exists (G:=A) {p : ℕ | p ∣ m}
  have hodd : Odd (Nat.card H) := by
    rw [←Nat.not_even_iff_odd,even_iff_two_dvd]
    intro dvd
    have hm := hH.1 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd,Nat.card_pos.ne'⟩)
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr hm)
  have cop : m.Coprime H.index := by
    by_contra bad
    obtain ⟨p,hp,hm,hi⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact hH.2 p (Nat.mem_primeFactors.mpr ⟨hp,hi,H.index_ne_zero_of_finite⟩) hm
  have dA : m ∣ Nat.card A := by
    have dv := (stabilizer A x).index_dvd_card
    rw [index_stabilizer_of_transitive,size] at dv
    exact (dvd_mul_left m 2).trans dv
  rw [←H.index_mul_card] at dA
  have dvd := cop.dvd_of_dvd_mul_left dA
  let _ : FaithfulSMul H V := ⟨fun h => Subtype.ext (eq_of_smul_eq_smul (M:=A) h)⟩
  have bound {u v : V} (h : G.Adj u v) : ∀ p, p.Prime → p ∣ Nat.card H → Nat.card (orbit (stabilizer H u) v) < p := by
    intro p hp hd
    let f (z : orbit (stabilizer H u) v) : orbit (stabilizer A u) v :=
      ⟨z.val, by obtain ⟨g,hg⟩ := z.property; exact ⟨⟨g.val.val,g.property⟩,hg⟩⟩
    have le := Nat.card_le_card_of_injective f (fun a b e =>
      Subtype.ext (congrArg (fun z : orbit (stabilizer A u) v => z.val) e))
    exact le.trans_lt (localSize h p hp (hH.1 p (Nat.mem_primeFactors.mpr ⟨hp,hd,Nat.card_pos.ne'⟩)))
  have free := prime_local_free G conn bound
  have le := Nat.card_le_card_of_injective _ (free x)
  rw [size] at le
  have card : Nat.card H=m := by
    obtain ⟨t,ht⟩ := dvd
    have pos := Nat.card_pos (α:=H)
    have mt : 0 < m := by obtain ⟨i,hi⟩ := odd; omega
    rcases t with _|_|t
    · simp_all
    · simpa using ht
    · have lower : 2*m ≤ m*(t+1+1) := by nlinarith
      have eq : Nat.card H = 2*m := by omega
      obtain ⟨i,hi⟩ := hodd
      omega
  have complete := odd_free_bipartite G c conn
    (fun (g : H) _ _ h => pres g.val h) free hodd (card ▸ size) x deg
  simpa only [card] using complete

/-- If the full group is transitive on vertices but fails to be transitive
on directed edges, every vertex stabilizer has a proper orbit on each of its
neighbors. -/
theorem local_orbit_lt_degree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (trans : ∀ x y : V, ∃ g : G ≃g G, g x = y)
    (nonarc : ¬ ∀ x y u v : V, G.Adj x y → G.Adj u v →
      ∃ g : G ≃g G, g x = u ∧ g y = v) {u v : V} (edge : G.Adj u v) :
    Nat.card (orbit (stabilizer (G ≃g G) u) v) < G.degree u := by
  classical
  let O := orbit (stabilizer (G ≃g G) u) v
  have subset : O ⊆ G.neighborSet u := by
    rintro a ⟨h,rfl⟩
    have hu : h.val u = u := h.property
    change G.Adj u (h.val v)
    simpa only [hu] using h.val.map_rel_iff.mpr edge
  have strict : O ⊂ G.neighborSet u := by
    apply (Set.ssubset_iff_of_subset subset).mpr
    by_contra! full
    apply nonarc
    have toEdge {a b : V} (adj : G.Adj a b) : ∃ h : G ≃g G, h u=a ∧ h v=b := by
      obtain ⟨g,hu⟩ := trans u a
      have mem : g.symm b ∈ G.neighborSet u := by
        change G.Adj u (g.symm b)
        apply g.map_rel_iff.mp
        simpa only [hu,RelIso.apply_symm_apply] using adj
      obtain ⟨h,hh⟩ := full (g.symm b) mem
      have fixed : h.val u=u := h.property
      have hit : h.val v=g.symm b := hh
      exact ⟨h.val.trans g,by simpa [fixed] using hu,by simp [hit]⟩
    intro a b z t h1 h2
    obtain ⟨f,fu,fv⟩ := toEdge h1
    obtain ⟨g,gu,gv⟩ := toEdge h2
    exact ⟨f.symm.trans g, by simp [←fu,gu],by simp [←fv,gv]⟩
  have card := Set.ncard_lt_ncard strict
  rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α:=G.neighborSet u),
    card_neighborSet_eq_degree] at card
  exact card

/-- Vertex-transitive cubic graphs with nontransitive local action and solvable
automorphism group have a regular odd-order action on each part at every
order twice an odd number. -/
theorem hall_nonarc {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Group.IsSolvable (G ≃g G)]
    (conn : G.Connected) (cubic : ∀ x, G.degree x = 3)
    (trans : ∀ x y : V, ∃ g : G ≃g G, g x = y) (bip : G.IsBipartite)
    (nonarc : ¬ ∀ x y u v : V, G.Adj x y → G.Adj u v →
      ∃ g : G ≃g G, g x = u ∧ g y = v)
    {m : ℕ} (odd : Odd m) (size : Nat.card V = 2*m) :
    ∃ k : ℕ, 2 ≤ k ∧ 25^k ≤ 625*m^4 ∧ cycleGraph (2^k) ⊑ G := by
  classical
  let A := G ≃g G
  let _ : Finite A := Finite.of_injective (fun g : G ≃g G => (g : V → V)) DFunLike.coe_injective
  let _ : IsPretransitive A V := ⟨trans⟩
  let x := Classical.choice conn.nonempty
  apply hall_local (A:=A) G (G.recolorOfEquiv finTwoEquiv bip.some) conn
    (fun g _ _ h => g.map_rel_iff.mpr h) odd size _ x (cubic x).ge
  intro u v h p hp hd
  have lt := local_orbit_lt_degree G trans nonarc h
  rw [cubic] at lt
  change Nat.card (orbit (stabilizer (G ≃g G) u) v) < p
  apply lt.trans_le
  have ne : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr hd)
  have := hp.two_le
  omega

/-- If all primes dividing the half-order exceed every degree, a solvable
transitive subgroup of the automorphism group suffices. -/
theorem hall_large_primes {A V : Type} [Group A] [Finite A] [Group.IsSolvable A]
    [Fintype V] [MulAction A V] [FaithfulSMul A V] [IsPretransitive A V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring Bool) (conn : G.Connected)
    (pres : ∀ g : A, ∀ ⦃u v⦄, G.Adj u v → G.Adj (g • u) (g • v))
    {m : ℕ} (odd : Odd m) (size : Nat.card V = 2*m)
    (small : ∀ u p, p.Prime → p ∣ m → G.degree u < p) (x : V) (deg : 3 ≤ G.degree x) :
    ∃ k : ℕ, 2 ≤ k ∧ 25^k ≤ 625*m^4 ∧ cycleGraph (2^k) ⊑ G := by
  classical
  apply hall_local (A:=A) G c conn pres odd size _ x deg
  intro u v adj p hp hd
  let f (z : orbit (stabilizer A u) v) : G.neighborSet u :=
    ⟨z.val, by
      obtain ⟨g,hg⟩ := z.property
      rw [←hg]
      change G.Adj u (g.val • v)
      simpa only [show g.val • u = u from g.property] using pres g.val adj⟩
  have le := Nat.card_le_card_of_injective f (fun a b e =>
    Subtype.ext (congrArg (fun z : G.neighborSet u => z.val) e))
  rw [Nat.card_eq_fintype_card (α:=G.neighborSet u),card_neighborSet_eq_degree] at le
  exact le.trans_lt (small u p hp hd)

/-- Cubic bipartite graphs of twice an order coprime to six, including orders
with multiple odd prime divisors and arbitrary arc-transitivity. -/
theorem cubic_solvable_coprime_six {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Group.IsSolvable (G ≃g G)]
    (conn : G.Connected) (cubic : ∀ x, G.degree x = 3)
    (trans : ∀ x y : V, ∃ g : G ≃g G, g x = y) (bip : G.IsBipartite)
    {m : ℕ} (cop : m.Coprime 6) (size : Nat.card V = 2*m) :
    ∃ k : ℕ, 2 ≤ k ∧ 25^k ≤ 625*m^4 ∧ cycleGraph (2^k) ⊑ G := by
  classical
  let A := G ≃g G
  let _ : Finite A := Finite.of_injective (fun g : G ≃g G => (g : V → V)) DFunLike.coe_injective
  let _ : IsPretransitive A V := ⟨trans⟩
  let x := Classical.choice conn.nonempty
  have small (p : ℕ) (hp : p.Prime) (hd : p ∣ m) : 3 < p := by
    by_contra! le
    have := hp.two_le
    have div : p ∣ 6 := by interval_cases p <;> decide
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,div⟩) cop
  have odd : Odd m := by
    rw [←Nat.not_even_iff_odd,even_iff_two_dvd]
    intro hd
    have := small 2 Nat.prime_two hd
    omega
  exact hall_large_primes (A:=A) G (G.recolorOfEquiv finTwoEquiv bip.some) conn
    (fun g _ _ h => g.map_rel_iff.mpr h) odd size (by simpa only [cubic] using
      fun (_ : V) => small) x (cubic x).ge

end OddOrbits
#print axioms OddOrbits.hall_local
#print axioms OddOrbits.hall_nonarc
#print axioms OddOrbits.hall_large_primes
#print axioms OddOrbits.cubic_solvable_coprime_six
#print axioms OddOrder.Isaacs.Ch03.hall_E_exists
