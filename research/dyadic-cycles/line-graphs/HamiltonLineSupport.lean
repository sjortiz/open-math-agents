import HamiltonLine

/-! Finite edge support suffices for the registered line-graph Hamiltonicity bridge. -/

namespace DyadicDetour

open SimpleGraph
open OMA.S_opg_hamiltonian_cycles_in_line_graphs (IsKConnected IsLineGraph)

variable {V W : Type}

theorem finite_vertex_support_of_finite_edges (G : SimpleGraph V) [Finite G.edgeSet] :
    G.support.Finite := by
  classical
  let : Fintype G.edgeSet := Fintype.ofFinite _
  let S := (Finset.univ : Finset G.edgeSet).biUnion (fun e => e.val.toFinset)
  have eq : (S : Set V) = G.support := by
    ext x
    constructor
    · intro h
      obtain ⟨e,_,hx⟩ := Finset.mem_biUnion.mp (show x ∈ S from h)
      have he := e.property
      have hxe := Sym2.mem_toFinset.mp hx
      obtain ⟨y,hy⟩ := Sym2.mem_iff_exists.mp hxe
      rw [hy] at he
      exact ⟨y,he⟩
    · rintro ⟨y,h⟩
      exact Finset.mem_biUnion.mpr
        ⟨⟨s(x,y),h⟩,Finset.mem_univ _,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)⟩
  rw [← eq]
  exact S.finite_toSet

/-- Removing isolated vertices leaves the line graph unchanged. -/
noncomputable def supportLineIso (G : SimpleGraph V) :
    (G.induce G.support).lineGraph ≃g G.lineGraph := by
  let f : (G.induce G.support).lineGraph ↪g G.lineGraph :=
    (Embedding.induce G.support).toCopy.toLineGraphEmbedding
  have surj : Function.Surjective f := by
    rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | h a b =>
      have hab : G.Adj a b := he
      let x : G.support := ⟨a,hab.mem_support_left⟩
      let y : G.support := ⟨b,hab.mem_support_right⟩
      exact ⟨⟨s(x,y),hab⟩,rfl⟩
  exact { toEquiv := Equiv.ofBijective f ⟨f.injective,surj⟩
          map_rel_iff' := f.map_rel_iff }

private theorem hamiltonian_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : G ≃g H) (h : G.IsHamiltonian) : H.IsHamiltonian := by
  intro hc
  have hcard := Fintype.card_congr e.toEquiv
  obtain ⟨v,p,hp⟩ := h (by rwa [hcard])
  refine ⟨e v,p.map e.toHom,Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_,?_⟩⟩
  · exact hp.isCycle.map e.injective
  · rw [Walk.length_map,hp.length_eq,hcard]

/-- Vertex connectivity in the catalogue definition is invariant under graph isomorphism. -/
theorem isKConnected_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] (e : G ≃g H) {k : ℕ}
    (h : IsKConnected G k) : IsKConnected H k := by
  classical
  refine ⟨h.1.trans_eq (Fintype.card_congr e.toEquiv), fun S hs => ?_⟩
  let T := S.map e.symm.toEquiv.toEmbedding
  have hm (x : V) : x ∈ T ↔ e x ∈ S := by
    constructor
    · intro hx
      obtain ⟨y,hy,hxy⟩ := Finset.mem_map.mp hx
      have hx' : e.symm y = x := hxy
      rwa [← hx',e.apply_symm_apply]
    · intro hx
      exact Finset.mem_map.mpr ⟨e x,hx,e.symm_apply_apply x⟩
  have bij : Set.BijOn e (↑T : Set V)ᶜ (↑S : Set W)ᶜ := by
    refine ⟨fun x hx => ?_,e.injective.injOn,fun y hy => ?_⟩
    · exact fun hz => hx ((hm x).mpr hz)
    · refine ⟨e.symm y,fun hx => ?_,e.apply_symm_apply y⟩
      apply hy
      change y ∈ S
      simpa only [e.apply_symm_apply] using (hm (e.symm y)).mp hx
  exact (e.induce bij).connected_iff.mp (h.2 T (by simpa [T] using hs))

private theorem edge_mem_vertex_support {G : SimpleGraph V} (e : G.edgeSet)
    {x : V} (hx : x ∈ e.val) : x ∈ G.support := by
  obtain ⟨y,hy⟩ := Sym2.mem_iff_exists.mp hx
  have he := e.property
  rw [hy] at he
  exact ⟨y,he⟩

/-- The finite-base theorem applies to an arbitrary vertex type with a finite edge set.
In particular infinitely many isolated vertices are allowed. -/
theorem hamiltonian_iff_dominating_trail_finite_edges (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    (size : 3 ≤ Fintype.card G.edgeSet) :
    G.lineGraph.IsHamiltonian ↔ ∃ (v : V) (p : G.Walk v v), p.IsTrail ∧
      ∀ e : G.edgeSet, ∃ u ∈ p.support, u ∈ e.val := by
  classical
  let : Fintype G.support := (finite_vertex_support_of_finite_edges G).fintype
  let H := G.induce G.support
  let : DecidableRel H.Adj := Classical.decRel _
  let e := supportLineIso G
  have sizeH : 3 ≤ Fintype.card H.edgeSet := by
    rw [Fintype.card_congr e.toEquiv]
    exact size
  let f : H ↪g G := Embedding.induce G.support
  have emap (a : H.edgeSet) : (e a).val = Sym2.map Subtype.val a.val := rfl
  constructor
  · intro h
    obtain ⟨a,p,htrail,hdom⟩ := (hamiltonian_iff_dominating_trail H sizeH).mp
      (hamiltonian_of_iso e.symm h)
    refine ⟨f a,p.map f.toHom,htrail.map f.injective,fun b => ?_⟩
    obtain ⟨u,hu,hu'⟩ := hdom (e.symm b)
    have heb := emap (e.symm b)
    rw [e.apply_symm_apply] at heb
    refine ⟨u.val, ?_, heb ▸ ?_⟩
    · rw [Walk.support_map]
      exact List.mem_map.mpr ⟨u,hu,rfl⟩
    · exact Sym2.mem_map.mpr ⟨u,hu',rfl⟩
  · rintro ⟨a,p,htrail,hdom⟩
    have hsub : ∀ u ∈ p.support, u ∈ G.support := by
      by_cases hnil : p.Nil
      · have hpos : 0 < Fintype.card G.edgeSet := (by decide : 0 < 3).trans_le size
        have hNE : Nonempty G.edgeSet := Fintype.card_pos_iff.mp hpos
        obtain ⟨b⟩ := hNE
        obtain ⟨v,hv,he⟩ := hdom b
        have hall : p.support = [a] := by cases p <;> simp_all
        intro u hu
        rw [hall,List.mem_singleton] at hu hv
        exact edge_mem_vertex_support b (hu.trans hv.symm ▸ he)
      · exact fun _ hu => mem_support_of_mem_walk_support p hnil hu
    let q := p.induce G.support hsub
    have hq : q.map f.toHom = p := p.map_induce hsub
    have hQT : q.IsTrail := (Walk.isTrail_map_iff_of_injective f.injective).mp (hq ▸ htrail)
    have hQD (b : H.edgeSet) : ∃ u ∈ q.support, u ∈ b.val := by
      obtain ⟨u,hu,he⟩ := hdom (e b)
      rw [emap] at he
      have hu' : u ∈ (q.map f.toHom).support := by rwa [hq]
      rw [Walk.support_map] at hu'
      obtain ⟨z,hz,hzu⟩ := List.mem_map.mp hu'
      obtain ⟨t,ht,htu⟩ := Sym2.mem_map.mp he
      change z.val = u at hzu
      have htz : t = z := Subtype.ext (htu.trans hzu.symm)
      exact ⟨z,hz,htz ▸ ht⟩
    exact hamiltonian_of_iso e
      ((hamiltonian_iff_dominating_trail H sizeH).mpr ⟨_,q,hQT,hQD⟩)

/-- For every registered line-graph representation, a dominating closed trail
in that actual base graph is equivalent to Hamiltonicity of the input graph. -/
theorem hamiltonian_iff_trail_of_representation {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [DecidableEq V] (e : G ≃g H.lineGraph) (size : 3 ≤ Fintype.card V) :
    G.IsHamiltonian ↔ ∃ (v : W) (p : H.Walk v v), p.IsTrail ∧
      ∀ a : H.edgeSet, ∃ u ∈ p.support, u ∈ a.val := by
  classical
  let : Fintype H.edgeSet := Fintype.ofEquiv V e.toEquiv
  have hsize : 3 ≤ Fintype.card H.edgeSet := by
    rw [← Fintype.card_congr e.toEquiv]
    exact size
  rw [← hamiltonian_iff_dominating_trail_finite_edges H hsize]
  exact ⟨hamiltonian_of_iso e,hamiltonian_of_iso e.symm⟩

/-- A finite-base version of the one remaining trail-existence assertion. -/
def FiniteBaseDominatingTrailClaim : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    IsKConnected H.lineGraph 4 →
    ∃ (v : W) (p : H.Walk v v), p.IsTrail ∧
      ∀ a : H.edgeSet, ∃ u ∈ p.support, u ∈ a.val

/-- The exact registered Thomassen statement is equivalent to the existence
of a dominating closed trail for finite bases with 4-connected line graph. -/
theorem registered_iff_finite_base_trail :
    (type_of% @OMA.S_opg_hamiltonian_cycles_in_line_graphs.main) ↔
      FiniteBaseDominatingTrailClaim := by
  classical
  constructor
  · intro h W _ _ H _ conn
    have yes := h H.edgeSet H.lineGraph ⟨W,H,⟨Iso.refl⟩⟩ conn
    exact (thomassen_finite_base_iff H conn).mp yes
  · intro h V _ _ G line conn
    obtain ⟨W,H,⟨e⟩⟩ := line
    let : Fintype H.edgeSet := Fintype.ofEquiv V e.toEquiv
    let : Fintype H.support := (finite_vertex_support_of_finite_edges H).fintype
    let B := H.induce H.support
    let : DecidableRel B.Adj := Classical.decRel _
    let e' : G ≃g B.lineGraph := e.trans (supportLineIso H).symm
    have cc := isKConnected_of_iso e' conn
    have witness := h H.support B cc
    exact hamiltonian_of_iso e'.symm ((thomassen_finite_base_iff B cc).mpr witness)

private theorem reachable_endpoints {G : SimpleGraph V} (edge : G.edgeSet) :
    ∀ x ∈ edge.val, ∀ y ∈ edge.val, G.Reachable x y := by
  rcases edge with ⟨e,he⟩
  induction e using Sym2.ind with
  | h a b =>
    have hab : G.Adj a b := he
    intro x hx y hy
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hy with rfl | rfl
    · exact Reachable.refl _
    · exact hab.reachable
    · exact hab.symm.reachable
    · exact Reachable.refl _

private theorem reachable_of_line_walk {G : SimpleGraph V}
    {a b : G.edgeSet} (p : G.lineGraph.Walk a b) :
    ∀ x ∈ a.val, ∀ y ∈ b.val, G.Reachable x y := by
  induction p with
  | nil => exact reachable_endpoints _
  | cons h _ ih =>
    intro x hx y hy
    obtain ⟨_,z,hz,hz'⟩ := lineGraph_adj_iff_exists.mp h
    exact (reachable_endpoints _ x hx z hz).trans (ih z hz' y hy)

/-- A connected line graph of a base with no isolated vertices has a connected base. -/
theorem base_connected_of_line_connected (G : SimpleGraph V)
    (h : G.lineGraph.Connected) (hn : ∀ a : V, ∃ b, G.Adj a b) : G.Connected := by
  have hv : Nonempty V := by
    obtain ⟨⟨e,_⟩⟩ := h.nonempty
    induction e using Sym2.ind with
    | h x _ => exact ⟨x⟩
  let : Nonempty V := hv
  refine Connected.mk (fun x y => ?_)
  obtain ⟨x',hx'⟩ := hn x
  obtain ⟨y',hy'⟩ := hn y
  let a : G.edgeSet := ⟨s(x,x'),hx'⟩
  let b : G.edgeSet := ⟨s(y,y'),hy'⟩
  obtain ⟨p⟩ := h a b
  exact reachable_of_line_walk p x (Sym2.mem_mk_left _ _) y (Sym2.mem_mk_left _ _)

/-- It is enough to produce the trail for finite **connected** bases. -/
theorem registered_iff_connected_finite_base_trail :
    (type_of% @OMA.S_opg_hamiltonian_cycles_in_line_graphs.main) ↔
    ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.Connected → IsKConnected H.lineGraph 4 →
      ∃ (v : W) (p : H.Walk v v), p.IsTrail ∧
        ∀ a : H.edgeSet, ∃ u ∈ p.support, u ∈ a.val := by
  classical
  constructor
  · intro h W _ _ H _ _ conn
    exact (registered_iff_finite_base_trail.mp h) W H conn
  · intro h V _ _ G line conn
    obtain ⟨W,H,⟨e⟩⟩ := line
    let : Fintype H.edgeSet := Fintype.ofEquiv V e.toEquiv
    let : Fintype H.support := (finite_vertex_support_of_finite_edges H).fintype
    let B := H.induce H.support
    let : DecidableRel B.Adj := Classical.decRel _
    let e' : G ≃g B.lineGraph := e.trans (supportLineIso H).symm
    have cc := isKConnected_of_iso e' conn
    have hc : B.lineGraph.Connected := by
      have h0 := cc.2 ∅ (by simp)
      have hEq : (↑(∅ : Finset B.edgeSet) : Set B.edgeSet)ᶜ = Set.univ := by
        ext x
        simp
      rw [hEq] at h0
      exact (induceUnivIso B.lineGraph).connected_iff.mp h0
    have base : B.Connected := base_connected_of_line_connected B hc (by
      intro x
      obtain ⟨y,hy⟩ := x.property
      exact ⟨⟨y,hy.mem_support_right⟩,hy⟩)
    exact hamiltonian_of_iso e'.symm ((thomassen_finite_base_iff B cc).mpr (h _ B base cc))

#print axioms finite_vertex_support_of_finite_edges
#print axioms hamiltonian_iff_dominating_trail_finite_edges
#print axioms hamiltonian_iff_trail_of_representation
#print axioms registered_iff_finite_base_trail
#print axioms registered_iff_connected_finite_base_trail

end DyadicDetour
