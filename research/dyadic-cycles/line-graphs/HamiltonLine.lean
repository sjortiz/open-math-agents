import Broersma
import OMAStatements.S_opg_hamiltonian_cycles_in_line_graphs

/-! The Harary–Nash-Williams characterization for the finite-base case of Thomassen's
registered problem. It follows by taking the full number of edges in the previously
checked interval of cycle lengths. A closed trail is allowed to have zero edges. -/
namespace DyadicDetour
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem hamiltonian_iff_dominating_trail (size : 3 ≤ Fintype.card G.edgeSet) :
    G.lineGraph.IsHamiltonian ↔ ∃ (v : V) (p : G.Walk v v), p.IsTrail ∧
      ∀ e : G.edgeSet, ∃ u ∈ p.support, u ∈ e.val := by
  classical
  have graphCycle : G.lineGraph.IsHamiltonian ↔
      cycleGraph (Fintype.card G.edgeSet) ⊑ G.lineGraph := by
    rw [cycleGraph_isContained_iff size]
    constructor
    · intro hh
      obtain ⟨v,p,hp⟩ := hh (by omega)
      exact ⟨v,p,hp.isCycle,hp.length_eq⟩
    · rintro ⟨v,p,cyc,len⟩ _
      exact ⟨v,p,Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨cyc,len⟩⟩
  rw [graphCycle, broersma size]
  constructor
  · rintro ⟨v,p,ht,_,hCard⟩
    have hfull : dominated p = Finset.univ := Finset.eq_univ_of_card _ (by
      apply le_antisymm (Finset.card_le_univ _)
      exact hCard)
    exact ⟨v,p,ht, fun e => (mem_dominated p e).mp (hfull ▸ Finset.mem_univ e)⟩
  · rintro ⟨v,p,ht,dom⟩
    have hfull : dominated p = Finset.univ :=
      Finset.eq_univ_of_forall (fun e => (mem_dominated p e).mpr (dom e))
    refine ⟨v,p,ht,?_,?_⟩
    · simpa only [edgeFinset_card] using ht.length_le_card_edgeFinset
    · simp [hfull]

/-- For a four-connected line graph it remains to construct one such trail. -/
theorem thomassen_finite_base_iff
    (connected : OMA.S_opg_hamiltonian_cycles_in_line_graphs.IsKConnected G.lineGraph 4) :
    G.lineGraph.IsHamiltonian ↔ ∃ (v : V) (p : G.Walk v v), p.IsTrail ∧
      ∀ e : G.edgeSet, ∃ u ∈ p.support, u ∈ e.val :=
  hamiltonian_iff_dominating_trail G (by have h := connected.1; omega)

end DyadicDetour
#print axioms DyadicDetour.hamiltonian_iff_dominating_trail
#print axioms DyadicDetour.thomassen_finite_base_iff
