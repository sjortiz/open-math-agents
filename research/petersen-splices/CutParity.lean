import StarMatching

/-! Matching parity across a two-edge cut and its use for Petersen edge colorings. -/

open SimpleGraph
namespace StarMatching

/-- A perfect matching cannot cross an even side at a single vertex. -/
private theorem not_single {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {M : G.Subgraph} (pm : M.IsPerfectMatching) (S : Finset V) (even : Even S.card)
    {a b : V} (ha : a ∈ S) (hb : b ∉ S) (edge : M.Adj a b)
    (only : ∀ x ∈ S, ∀ y ∉ S, M.Adj x y → x=a) : False := by
  classical
  let U := S.erase a
  let T := M.spanningCoe.induce (U : Set V)
  have partner := Subgraph.isPerfectMatching_iff.mp pm
  have total : (⊤ : T.Subgraph).IsPerfectMatching := by
    apply Subgraph.isPerfectMatching_iff.mpr
    intro x
    obtain ⟨xn,xs⟩ := Finset.mem_erase.mp x.property
    obtain ⟨y,xy,unique⟩ := partner x.val
    have ys : y ∈ S := by by_contra neg; exact xn (only x.val xs y neg xy)
    have yn : y≠a := by
      intro e
      subst y
      have eq := (partner a).unique xy.symm edge
      exact hb (eq ▸ xs)
    let yy : (U : Set V) := ⟨y,Finset.mem_erase.mpr ⟨yn,ys⟩⟩
    exact ⟨yy,xy,fun z h => Subtype.ext (unique z.val h)⟩
  have parity := total.even_card
  change Even (Fintype.card U) at parity
  rw [Fintype.card_coe,show U=S.erase a from rfl,Finset.card_erase_of_mem ha] at parity
  have pos := Finset.card_pos.mpr ⟨a,ha⟩
  obtain ⟨i,hi⟩ := even
  obtain ⟨j,hj⟩ := parity
  omega

/-- For an even vertex side with only two possible outgoing edges, each
perfect matching uses both or neither. -/
theorem matching_two_cut {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {M : G.Subgraph} (pm : M.IsPerfectMatching) (S : Finset V) (even : Even S.card)
    {a b c d : V} (ha : a ∈ S) (hb : b ∉ S) (hc : c ∈ S) (hd : d ∉ S)
    (cut : ∀ x∈S, ∀ y∉S, G.Adj x y → (x=a ∧ y=b) ∨ (x=c ∧ y=d)) :
    M.Adj a b ↔ M.Adj c d := by
  constructor
  · intro edge
    by_contra absent
    apply not_single pm S even ha hb edge
    intro x hx y hy xy
    rcases cut x hx y hy (M.adj_sub xy) with h|⟨rfl,rfl⟩
    · exact h.1
    · exact (absent xy).elim
  · intro edge
    by_contra absent
    apply not_single pm S even hc hd edge
    intro x hx y hy xy
    rcases cut x hx y hy (M.adj_sub xy) with ⟨rfl,rfl⟩|h
    · exact (absent xy).elim
    · exact h.1

/-- For any target whose perfect matchings distinguish its edges, a
star-bijective coloring gives the two cut edges the same target edge. -/
theorem maps_two_cut {V W : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : SimpleGraph W} [DecidableRel T.Adj]
    {φ : Sym2 V → Sym2 W} (stars : StarMap G T φ)
    (separates : ∀ e∈T.edgeSet, ∀ f∈T.edgeSet,
      (∀ M : T.Subgraph, M.IsPerfectMatching → (e ∈ M.edgeSet ↔ f ∈ M.edgeSet)) → e=f)
    (S : Finset V) (even : Even S.card)
    {a b c d : V} (ha : a ∈ S) (hb : b ∉ S) (hc : c ∈ S) (hd : d ∉ S)
    (ab : G.Adj a b) (cd : G.Adj c d)
    (cut : ∀ x∈S, ∀ y∉S, G.Adj x y → (x=a ∧ y=b) ∨ (x=c ∧ y=d)) :
    φ s(a,b)=φ s(c,d) := by
  apply separates _ (maps_edges stars ab) _ (maps_edges stars cd)
  intro M pm
  have h := matching_two_cut (pull_perfect stars pm) S even ha hb hc hd cut
  change (G.Adj a b ∧ _ ↔ G.Adj c d ∧ _) at h
  simpa only [ab,cd,true_and] using h

/-- An edge whose membership differs in two perfect matchings cannot be a bridge. -/
theorem not_bridge_of_matchings {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : G.Subgraph} (pa : A.IsPerfectMatching) (pb : B.IsPerfectMatching)
    {a b : V} (uses : A.Adj a b) (avoids : ¬ B.Adj a b) : ¬ G.IsBridge s(a,b) := by
  classical
  intro bridge
  let D := G.deleteEdges {s(a,b)}
  let S : Finset V := Finset.univ.filter fun v => D.Reachable a v
  have mem (v : V) : v∈S ↔ D.Reachable a v := by simp [S]
  have ha : a∈S := (mem a).mpr .rfl
  have hb : b∉S := fun h => isBridge_iff.mp bridge ((mem b).mp h)
  have crossing {x y : V} (hx : x∈S) (hy : y∉S) (edge : G.Adj x y) : x=a ∧ y=b := by
    have eq : s(x,y)=s(a,b) := by
      by_contra diff
      have ed : D.Adj x y := deleteEdges_adj.mpr ⟨edge,by simpa only [Set.mem_singleton_iff] using diff⟩
      exact hy ((mem y).mpr (((mem x).mp hx).trans ed.reachable))
    rcases Sym2.eq_iff.mp eq with e | ⟨rfl,rfl⟩
    · exact e
    · exact (hb hx).elim
  let J := B.spanningCoe.induce (S : Set V)
  have total : (⊤ : J.Subgraph).IsPerfectMatching := by
    apply Subgraph.isPerfectMatching_iff.mpr
    intro x
    obtain ⟨y,xy,uniq⟩ := Subgraph.isPerfectMatching_iff.mp pb x.val
    have ys : y∈S := by
      by_contra ny
      obtain ⟨ex,ey⟩ := crossing x.property ny (B.adj_sub xy)
      exact avoids (ex ▸ ey ▸ xy)
    exact ⟨⟨y,ys⟩,xy,fun z hz => Subtype.ext (uniq z.val hz)⟩
  have even := total.even_card
  change Even (Fintype.card S) at even
  rw [Fintype.card_coe] at even
  exact not_single pa S even ha hb uses (fun _ hx _ hy e => (crossing hx hy (A.adj_sub e)).1)

/-- In a uniform cover of positive multiplicity strictly less than its size,
every edge occurs in some matching and is absent in another. -/
theorem cover_bridgeless {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k m : ℕ} {M : Fin k → G.Subgraph} (cover : BergeFulkersonConjecture.IsPerfectMatchingCover G k m M)
    (pos : 0 < m) (proper : m < k) : G.IsBridgeless := by
  classical
  intro e he
  induction e using Sym2.inductionOn with | _ a b =>
    let used := Finset.univ.filter fun i => s(a,b) ∈ (M i).edgeSet
    have sz : used.card=m := cover.2 _ he
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (sz ▸ pos : 0 < used.card)
    obtain ⟨j,hj⟩ : ∃ j : Fin k, j∉used := by
      by_contra! h
      have eq : used=Finset.univ := Finset.eq_univ_of_forall h
      rw [eq,Finset.card_univ,Fintype.card_fin] at sz
      omega
    exact not_bridge_of_matchings (cover.1 i) (cover.1 j)
      ((Finset.mem_filter.mp hi).2 : s(a,b)∈(M i).edgeSet)
      (fun mem => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩))

end StarMatching
#print axioms StarMatching.matching_two_cut
#print axioms StarMatching.maps_two_cut
#print axioms StarMatching.cover_bridgeless
