import FormalConjectures.Wikipedia.BergeFulkersonConjecture

/-! Matching-cover pullback for arbitrary target graphs, generalized from the merged Petersen reduction. -/

open SimpleGraph BergeFulkersonConjecture
namespace StarMatching

/-- Jaeger's local star-bijection condition with an arbitrary target graph. -/
def StarMap {V W : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : SimpleGraph W) [DecidableRel T.Adj]
    (φ : Sym2 V → Sym2 W) : Prop :=
  ∀ v : V, ∃ a : W, (G.incidenceFinset v).image φ = T.incidenceFinset a ∧
    Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V))

def pull {V W : Type} (G : SimpleGraph V) {T : SimpleGraph W}
    (φ : Sym2 V → Sym2 W) (M : T.Subgraph) : G.Subgraph where
  verts := Set.univ
  Adj v w := G.Adj v w ∧ φ s(v,w) ∈ M.edgeSet
  adj_sub h := h.1
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩

theorem pull_edge_iff {V W : Type} (G : SimpleGraph V) {T : SimpleGraph W}
    (φ : Sym2 V → Sym2 W) (M : T.Subgraph) (e : Sym2 V) :
    e ∈ (pull G φ M).edgeSet ↔ e ∈ G.edgeSet ∧ φ e ∈ M.edgeSet := by
  induction e using Sym2.inductionOn with | _ v w => rfl

theorem maps_edges {V W : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : SimpleGraph W} [DecidableRel T.Adj]
    {φ : Sym2 V → Sym2 W} (stars : StarMap G T φ) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    φ e ∈ T.edgeSet := by
  induction e using Sym2.inductionOn with
  | _ v w =>
    obtain ⟨a, hstar, _⟩ := stars v
    have hv : s(v, w) ∈ G.incidenceFinset v :=
      (G.mem_incidenceFinset _ _).2 (G.mk'_mem_incidenceSet_left_iff.2 he)
    have hmem : φ s(v, w) ∈ T.incidenceFinset a := by
      rw [← hstar]
      exact Finset.mem_image_of_mem φ hv
    exact T.incidenceSet_subset a ((T.mem_incidenceFinset _ _).1 hmem)

theorem pull_perfect {V W : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : SimpleGraph W} [DecidableRel T.Adj]
    {φ : Sym2 V → Sym2 W} (stars : StarMap G T φ) {M : T.Subgraph} (hM : M.IsPerfectMatching) :
    (pull G φ M).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  obtain ⟨a, hstar, hinj⟩ := stars v
  obtain ⟨b, hab, unique⟩ := Subgraph.isPerfectMatching_iff.mp hM a
  have hab_star : s(a, b) ∈ T.incidenceFinset a :=
    (T.mem_incidenceFinset _ _).2
      (T.mk'_mem_incidenceSet_left_iff.2 (M.adj_sub hab))
  rw [← hstar] at hab_star
  obtain ⟨e, he, himage⟩ := Finset.mem_image.mp hab_star
  have he_inc := (G.mem_incidenceFinset _ _).1 he
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he_inc.2
  have hw : (pull G φ M).Adj v w :=
    ⟨G.mk'_mem_incidenceSet_left_iff.1 he_inc, himage ▸ Subgraph.mem_edgeSet.2 hab⟩
  refine ⟨w, hw, ?_⟩
  intro u hu
  change G.Adj v u ∧ φ s(v, u) ∈ M.edgeSet at hu
  have hu_star : s(v, u) ∈ G.incidenceFinset v :=
    (G.mem_incidenceFinset _ _).2 (G.mk'_mem_incidenceSet_left_iff.2 hu.1)
  have hu_image : φ s(v, u) ∈ T.incidenceFinset a := by
    rw [← hstar]
    exact Finset.mem_image_of_mem φ hu_star
  have hu_inc := (T.mem_incidenceFinset _ _).1 hu_image
  obtain ⟨c, hc⟩ := Sym2.mem_iff_exists.mp hu_inc.2
  have hac : M.Adj a c := Subgraph.mem_edgeSet.1 (hc ▸ hu.2)
  have hcb : c = b := unique c hac
  subst c
  exact Sym2.congr_right.1 (hinj hu_star he (hc.trans himage.symm))

/-- Pull back a matching cover through the star bijections of a target-graph coloring. -/
theorem lift_cover {V W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj] [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (φ : Sym2 V → Sym2 W)
    (stars : StarMap G T φ)
    {k m : ℕ} {M : Fin k → T.Subgraph} (cover : IsPerfectMatchingCover T k m M) :
    ∃ N : Fin k → G.Subgraph, IsPerfectMatchingCover G k m N := by
  classical
  refine ⟨fun i => pull G φ (M i),fun i => pull_perfect stars (cover.1 i),?_⟩
  intro e he
  convert cover.2 (φ e) (maps_edges stars he) using 1
  congr 1
  ext i
  simp [pull_edge_iff,he]

end StarMatching
#print axioms StarMatching.lift_cover
