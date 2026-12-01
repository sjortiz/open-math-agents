import EdgeFree

/-! Edge-regular three-group actions on cubic bipartite graphs. -/

open SimpleGraph MulAction Finset
namespace OddOrbits

/-- If adjacent vertices x,y have stabilizers acting transitively on their
neighbors in a connected graph, those two stabilizers generate every group
element preserving the two parts and acting on that component. -/
private theorem generate_of_stars {P V : Type} [Group P] [MulAction P V] (G : SimpleGraph V)
    (conn : G.Connected) (pres : ∀ g : P, ∀ ⦃u v⦄, G.Adj u v → G.Adj (g • u) (g • v))
    (x y : V) (sep : ∀ g h : P, g • x ≠ h • y)
    (sx : ∀ z, G.Adj x z → ∃ h : stabilizer P x, h • y=z)
    (sy : ∀ z, G.Adj y z → ∃ h : stabilizer P y, h • x=z) :
    stabilizer P x ⊔ stabilizer P y=⊤ := by
  let H := stabilizer P x
  let K := stabilizer P y
  let T := H ⊔ K
  let reached (v : V) := (∃ a ∈ T, a • x = v) ∨ ∃ a ∈ T, a • y=v
  have across {u v : V} (edge : G.Adj u v) {b d : V} (a : P) (ha : a ∈ T) (hit : a • b = u)
      (star : ∀ w, G.Adj b w → ∃ h : stabilizer P b, h • d=w)
      (inc : stabilizer P b ≤ T) : ∃ a ∈ T, a • d=v := by
    have adj := pres a⁻¹ edge
    rw [←hit,inv_smul_smul] at adj
    obtain ⟨h,hw⟩ := star _ adj
    refine ⟨a*h.val,T.mul_mem ha (inc h.property),?_⟩
    rw [mul_smul,show h.val • d=a⁻¹ • v from hw,smul_inv_smul]
  have step {u v : V} (e : G.Adj u v) (h : reached u) : reached v := by
    rcases h with ⟨a,ha,hit⟩|⟨a,ha,hit⟩
    · exact Or.inr (across e a ha hit sx le_sup_left)
    · exact Or.inl (across e a ha hit sy le_sup_right)
  have all (v : V) : reached v := by
    obtain ⟨w⟩ := conn.preconnected x v
    have go {a b : V} (q : G.Walk a b) (h : reached a) : reached b := by
      induction q with
      | nil => exact h
      | cons e _ ih => exact ih (step e h)
    exact go w (Or.inl ⟨1,T.one_mem,one_smul _ _⟩)
  apply top_unique
  intro g _
  rcases all (g • x) with ⟨a,ha,hit⟩|⟨a,_,hit⟩
  · have h : a⁻¹*g ∈ H := by change (a⁻¹*g) • x=x; rw [mul_smul,←hit,inv_smul_smul]
    have mem := T.mul_mem ha (show a⁻¹*g ∈ T from (show H ≤ T from le_sup_left) h)
    simpa using mem
  · exact (sep g a hit.symm).elim

theorem three_edge_stabilizers {P V : Type} [Group P] [Finite P] [Fintype V] [MulAction P V]
    [FaithfulSMul P V] (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (c : G.Coloring Bool) (cubic : ∀ v, G.degree v=3)
    (pres : ∀ g : P, ∀ ⦃u v⦄, G.Adj u v → G.Adj (g • u) (g • v))
    {n : ℕ} (sizeP : Nat.card P=3^(n+1)) (sizeV : Nat.card V=2*3^n)
    {x y : V} (xy : G.Adj x y) :
    Nat.card (stabilizer P x)=3 ∧ Nat.card (stabilizer P y)=3 ∧
    stabilizer P x ⊔ stabilizer P y=⊤ := by
  classical
  have pgroup : IsPGroup 3 P := IsPGroup.of_card sizeP
  have odd : Odd (Nat.card P) := sizeP ▸ (show Odd 3 by decide).pow
  have colors := odd_preserves_parts G c conn pres odd
  have sep (g h : P) : g • x ≠ h • y := by
    intro e
    exact c.valid xy ((colors g x).symm.trans ((congrArg c e).trans (colors h y)))
  have inj := edge_free_three pgroup G conn (fun v => (cubic v).le) pres xy
  let e (g : P) : G.edgeSet := ⟨s(g • x,g • y),pres g xy⟩
  have ei : Function.Injective e := by
    intro a b eq
    have h := congrArg Subtype.val eq
    rcases Sym2.eq_iff.mp h with ⟨hx,hy⟩|⟨hx,_⟩
    · exact inj (Prod.ext hx hy)
    · exact (sep a b hx).elim
  have same : Nat.card G.edgeSet=Nat.card P := by
    have sum := G.sum_degrees_eq_twice_card_edges
    simp only [cubic,sum_const,card_univ,nsmul_eq_mul] at sum
    rw [←Nat.card_eq_fintype_card,sizeV] at sum
    rw [Nat.card_eq_fintype_card,card_edgeSet,sizeP,pow_succ]
    norm_num at sum ⊢
    omega
  have surj := (ei.bijective_of_nat_card_le same.le).2
  have lifts {u v : V} (uv : G.Adj u v) (col : c u = c x) : ∃ g : P, g • x=u ∧ g • y=v := by
    obtain ⟨g,h⟩ := surj ⟨s(u,v),uv⟩
    have eq := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp eq with h|⟨_,hy⟩
    · exact ⟨g,h⟩
    · exact (c.valid xy (col.symm.trans ((congrArg c hy).symm.trans (colors g y)))).elim
  have sx (z) (xz : G.Adj x z) : ∃ h : stabilizer P x, h • y=z := by
    obtain ⟨g,hg,hit⟩ := lifts xz rfl
    exact ⟨⟨g,hg⟩,hit⟩
  have sy (z) (yz : G.Adj y z) : ∃ h : stabilizer P y, h • x=z := by
    have col := (show ∀ a b d : Bool, a ≠ b → b ≠ d → d=a by decide) _ _ _ (c.valid xy) (c.valid yz)
    obtain ⟨g,hit,hg⟩ := lifts yz.symm col
    exact ⟨⟨g,hg⟩,hit⟩
  have count {u v : V} (uv : G.Adj u v)
      (star : ∀ z, G.Adj u z → ∃ h : stabilizer P u, h • v=z) : Nat.card (stabilizer P u)=3 := by
    let f (h : stabilizer P u) : G.neighborSet u := ⟨h • v,by
      have keep := pres h.val uv
      rw [show h.val • u=u from h.property] at keep
      exact keep⟩
    have free := edge_free_three pgroup G conn (fun z => (cubic z).le) pres uv
    have bij : Function.Bijective f := by
      constructor
      · intro a b eq
        exact Subtype.ext (free (Prod.ext (a.property.trans b.property.symm) (congrArg Subtype.val eq)))
      · intro z
        obtain ⟨h,hit⟩ := star z.val z.property
        exact ⟨h,Subtype.ext hit⟩
    simpa only [Nat.card_eq_fintype_card (α:=G.neighborSet u),card_neighborSet_eq_degree,cubic] using
      Nat.card_congr (Equiv.ofBijective f bij)
  exact ⟨count xy sx,count xy.symm sy,generate_of_stars G conn pres x y sep sx sy⟩

end OddOrbits
#print axioms OddOrbits.three_edge_stabilizers
