import G52Matching
import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3

/-! Exact catalogue residual after extending the Petersen transfer to its explicit obstruction. -/

open SimpleGraph BergeFulkersonConjecture OMA.PetersenDisproof
namespace G52Matching

theorem of_g52_coloring {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {φ : Sym2 V → Sym2 (Fin 52)}
    (color : StarMatching.StarMap G G52 φ) :
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M := by
  obtain ⟨M,hM⟩ := six_cover
  exact StarMatching.lift_cover G52 G φ color hM

/-- The added class contains a bridgeless cubic graph lying outside the
Petersen-colorable branch of the merged reduction. -/
theorem strictly_adds_graph :
    IsCubic G52 ∧ G52.IsBridgeless ∧
    (∃ φ, StarMatching.StarMap G52 G52 φ) ∧
    (¬ ∃ φ, PetersenColoringConjecture.IsPetersenColoring G52 φ) ∧
    (∃ M : Fin 6 → G52.Subgraph, IsPerfectMatchingCover G52 6 2 M) := by
  refine ⟨cubic,bridgeless,⟨id,fun v => ⟨v,by simp,Set.injOn_id _⟩⟩,no_petersen,six_cover⟩

/-- It suffices to prove the exact registered residual on graphs with neither
a Petersen coloring nor a G52 coloring. -/
theorem residual_iff :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3.H2 ↔
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsCubic G → G.IsBridgeless →
      (¬ ∃ φ, StarMatching.StarMap G petersenGraph φ) →
      (¬ ∃ φ, StarMatching.StarMap G G52 φ) →
      ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M := by
  constructor
  · intro h V _ _ G _ hc hb hp _
    exact h G hc hb hp
  · intro h V _ _ G _ hc hb hp
    by_cases ex : ∃ φ, StarMatching.StarMap G G52 φ
    · obtain ⟨φ,color⟩ := ex
      exact of_g52_coloring G color
    · exact h G hc hb hp ex

end G52Matching
#print axioms G52Matching.of_g52_coloring
#print axioms G52Matching.strictly_adds_graph
#print axioms G52Matching.residual_iff
