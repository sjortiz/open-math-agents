import EdgeOrbits

/-! The prime-three case, including graphs which are transitive on arcs. -/

open SimpleGraph MulAction
namespace OddOrbits

private theorem free_on_two {M V : Type} [Group M] [Finite M] [Finite V] [MulAction M V]
    (size : Nat.card V=2*Nat.card M) (x y : V)
    (sep : ∀ a b : M, a • x ≠ b • y)
    (fx : Function.Injective (fun g : M => g • x)) (fy : Function.Injective (fun g : M => g • y)) :
    ∀ v : V, Function.Injective (fun g : M => g • v) := by
  let f (q : Bool × M) : V := if q.1 then q.2 • y else q.2 • x
  have inj : Function.Injective f := by
    rintro ⟨i,g⟩ ⟨j,h⟩ e
    cases i <;> cases j
    · exact congrArg (Prod.mk false) (fx e)
    · exact (sep _ _ e).elim
    · exact (sep _ _ e.symm).elim
    · exact congrArg (Prod.mk true) (fy e)
  have onto := (inj.bijective_of_nat_card_le (by rw [size,Nat.card_prod]; simp)).2
  intro v
  obtain ⟨⟨i,g⟩,rfl⟩ := onto v
  cases i <;> intro a b eq
  · change a • g • x=b • g • x at eq
    rw [←mul_smul,←mul_smul] at eq
    exact mul_right_cancel (fx eq)
  · change a • g • y=b • g • y at eq
    rw [←mul_smul,←mul_smul] at eq
    exact mul_right_cancel (fy eq)

/-- The case where the larger three-power divides the transitive group's order. -/
theorem edge_regular_three {P V : Type} [Group P] [Finite P] [Fintype V] [MulAction P V]
    [FaithfulSMul P V] (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (c : G.Coloring Bool) (cubic : ∀ v, G.degree v=3)
    (pres : ∀ g : P, ∀ ⦃u v⦄, G.Adj u v → G.Adj (g • u) (g • v))
    {n : ℕ} (hn : 1≤n) (sizeP : Nat.card P=3^(n+1)) (sizeV : Nat.card V=2*3^n)
    {x y : V} (xy : G.Adj x y) :
    ∃ k : ℕ, 2 ≤ k ∧ 25^k ≤ 625*(3^n)^4 ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨cx,cy,gen⟩ := three_edge_stabilizers G conn c cubic pres sizeP sizeV xy
  obtain ⟨M,_,card,ax,ay⟩ := two_stabilizers (by decide : Nat.Prime 3) hn sizeP _ _ cx cy gen
  have inject {z : V}
      (avoid : ∀ g ∈ stabilizer P z, g ∈ M → g=1) : Function.Injective (fun g : M => g • z) := by
    intro a b hit
    change a.val • z=b.val • z at hit
    have hz : b.val⁻¹*a.val ∈ stabilizer P z := by change (b.val⁻¹*a.val) • z=z; rw [mul_smul,hit,inv_smul_smul]
    exact Subtype.ext (inv_mul_eq_one.mp (avoid _ hz (M.mul_mem (M.inv_mem b.property) a.property))).symm
  have odd : Odd (Nat.card M) := card ▸ (show Odd 3 by decide).pow
  have keep (g : M) {u v : V} (e : G.Adj u v) : G.Adj (g • u) (g • v) := pres g.val e
  have colors := odd_preserves_parts G c conn keep odd
  have sep (a b : M) : a • x ≠ b • y := fun e =>
    c.valid xy ((colors a x).symm.trans ((congrArg c e).trans (colors b y)))
  have free := free_on_two (card ▸ sizeV) x y sep (inject ax) (inject ay)
  let _ := (IsPGroup.of_card card).isNilpotent
  have done := odd_free_bipartite G c conn keep free odd (card ▸ sizeV) x (cubic x).ge
  simpa only [card] using done

/-- Vertex-transitive cubic bipartite graphs on twice a power of three. -/
theorem cubic_bipartite_three_power {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (conn : G.Connected) (cubic : ∀ x, G.degree x=3)
    (trans : ∀ x y : V, ∃ g : G ≃g G, g x=y) (bip : G.IsBipartite)
    {n : ℕ} (size : Fintype.card V=2*3^n) :
    ∃ k : ℕ, 2 ≤ k ∧ 25^k ≤ 625*(3^n)^4 ∧ cycleGraph (2^k) ⊑ G := by
  classical
  let A := G ≃g G
  let _ : Finite A := Finite.of_injective (fun g : G ≃g G => (g : V → V)) DFunLike.coe_injective
  let _ : IsPretransitive A V := ⟨trans⟩
  let x := Classical.choice conn.nonempty
  let c := G.recolorOfEquiv finTwoEquiv bip.some
  have sv : Nat.card V = 2*3^n := by simpa only [Nat.card_eq_fintype_card] using size
  have hn : 1 ≤ n := by
    by_contra! h
    have z : n=0 := by omega
    rw [z,pow_zero,mul_one] at size
    have dg := G.degree_lt_card_verts x
    rw [cubic,size] at dg
    omega
  have d : Nat.card V ∣ Nat.card A := by
    rw [←index_stabilizer_of_transitive A x]
    exact (stabilizer A x).index_dvd_card
  by_cases big : 3^(n+1) ∣ Nat.card A
  · obtain ⟨P,card⟩ := Sylow.exists_subgroup_card_pow_prime (G:=A) 3 big
    let _ : FaithfulSMul P V := ⟨fun h => Subtype.ext (eq_of_smul_eq_smul h)⟩
    obtain ⟨y,xy⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [cubic]; decide)
    exact edge_regular_three G conn c cubic (fun g _ _ h => g.val.map_rel_iff.mpr h) hn card sv xy
  · obtain ⟨P,card⟩ := Sylow.exists_subgroup_card_pow_prime (G:=A) 3 ((dvd_mul_left (3^n) 2).trans (sv ▸ d))
    have pgroup := IsPGroup.of_card card
    have no (z : V) : ¬3 ∣ Nat.card (stabilizer A z) := by
      rintro ⟨q,hq⟩
      apply big
      refine ⟨2*q,?_⟩
      rw [←(stabilizer A z).index_mul_card,index_stabilizer_of_transitive,sv,hq,pow_succ]
      ring
    have free (z : V) : Function.Injective (fun g : P => g • z) := by
      let I := stabilizer P z
      let f : I →* stabilizer A z :=
        { toFun := fun h => ⟨h.val.val,h.property⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
      have inj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun u : stabilizer A z => u.val) h))
      have dvd := Subgroup.card_dvd_of_injective f inj
      obtain ⟨r,cr⟩ := (pgroup.to_subgroup I).exists_card_eq
      have r0 : r=0 := by
        by_contra! ne
        apply no z
        refine (dvd_trans ?_ dvd)
        rw [cr]
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
        rw [pow_succ]
        exact dvd_mul_left _ _
      have bot : I=⊥ := (Subgroup.eq_bot_iff_card I).mpr (by rw [cr,r0,pow_zero])
      intro a b hit
      change a • z=b • z at hit
      have mem : b⁻¹*a ∈ I := by change (b⁻¹*a) • z=z; rw [mul_smul,hit,inv_smul_smul]
      rw [bot,Subgroup.mem_bot] at mem
      exact (inv_mul_eq_one.mp mem).symm
    let _ := pgroup.isNilpotent
    have done := odd_free_bipartite (A:=P) G c conn (fun g _ _ e => g.val.map_rel_iff.mpr e) free
      (card ▸ (show Odd 3 by decide).pow) (card ▸ sv) x (cubic x).ge
    simpa only [card] using done

end OddOrbits
#print axioms OddOrbits.cubic_bipartite_three_power
