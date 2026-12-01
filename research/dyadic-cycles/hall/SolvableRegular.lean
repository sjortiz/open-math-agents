import OddEdgeOrbits
import SolvableStabilizers

/-! Odd Hall subgroups acting regularly on the edges. -/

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

/-- Every faithful odd-order solvable group acting regularly on the edges of a
connected cubic bipartite graph gives a dyadic cycle. -/
theorem solvable_edge_regular {P V : Type} [Group P] [Finite P] [Group.IsSolvable P]
    [Fintype V] [MulAction P V] [FaithfulSMul P V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring Bool) (conn : G.Connected)
    (cubic : ∀ z, G.degree z=3)
    (keepP : ∀ a : P, ∀ ⦃u v⦄, G.Adj u v → G.Adj (a • u) (a • v))
    {m : ℕ} (oddM : Odd m) (odd : Odd (Nat.card P)) (sizeP : Nat.card P=3*m)
    (sizeV : Nat.card V=2*m) {x y : V} (xy : G.Adj x y) :
    ∃ k : ℕ, 2 ≤ k ∧ 25^k ≤ 625*m^4 ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨cx,cy,gen,_⟩ := odd_edge_stabilizers G conn c cubic keepP odd sizeP sizeV xy
  obtain ⟨M,_,idx,hx,hy⟩ := solvable_separates (by decide : Nat.Prime 3) P _ _ cx cy gen
  have card : Nat.card M=m := by
    have eq := M.index_mul_card
    rw [idx,sizeP] at eq
    omega
  have avoid (L : Subgroup P) (sz : Nat.card L=3) (ne : ¬ L≤M) :
      ∀ a∈L, a∈M → a=1 := by
    let _ : Fact (Nat.card L).Prime := ⟨sz ▸ (by decide : Nat.Prime 3)⟩
    rcases (M.comap L.subtype).eq_bot_or_eq_top_of_prime_card with h|h
    · intro a ha hm
      have mem : (⟨a,ha⟩ : L) ∈ M.comap L.subtype := hm
      rw [h,Subgroup.mem_bot] at mem
      exact congrArg Subtype.val mem
    · apply False.elim (ne ?_)
      intro a ha
      have mem : (⟨a,ha⟩ : L) ∈ M.comap L.subtype := h ▸ Subgroup.mem_top _
      exact mem
  have ax := avoid _ cx hx
  have ay := avoid _ cy hy
  have inject {z : V}
      (avoid : ∀ g ∈ stabilizer P z, g ∈ M → g=1) : Function.Injective (fun g : M => g • z) := by
    intro a b hit
    change a.val • z=b.val • z at hit
    have hz : b.val⁻¹*a.val ∈ stabilizer P z := by change (b.val⁻¹*a.val) • z=z; rw [mul_smul,hit,inv_smul_smul]
    exact Subtype.ext (inv_mul_eq_one.mp (avoid _ hz (M.mul_mem (M.inv_mem b.property) a.property))).symm
  have oddH : Odd (Nat.card M) := card ▸ oddM
  have keep (g : M) {u v : V} (e : G.Adj u v) : G.Adj (g • u) (g • v) := keepP g.val e
  have colors := odd_preserves_parts G c conn keep oddH
  have sep (a b : M) : a • x ≠ b • y := fun e =>
    c.valid xy ((colors a x).symm.trans ((congrArg c e).trans (colors b y)))
  have free := free_on_two (card ▸ sizeV) x y sep (inject ax) (inject ay)
  have done := odd_free_bipartite G c conn keep free oddH (card ▸ sizeV) x (cubic x).ge
  simpa only [card] using done

end OddOrbits
#print axioms OddOrbits.solvable_edge_regular
