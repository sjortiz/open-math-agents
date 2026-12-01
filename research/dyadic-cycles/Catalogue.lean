import Boundary
import FormalConjectures.ErdosProblems.«64»

/-! Match the catalogue conclusion and check two concrete input graphs. -/

open SimpleGraph
namespace DyadicHamilton
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The exact existential cycle conclusion appearing in Erdős 64, on the constructed graph. -/
theorem catalogue_conclusion_iff (G : SimpleGraph V) (s t : V) :
    let H := flatGadget G s t (padding (Fintype.card V))
    (∃ k : ℕ, ∃ v, ∃ c : H.Walk v v, k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k) ↔
      ∃ p : G.Walk s t, p.IsHamiltonian := by
  rw [flat_hamilton_iff_dyadic]
  constructor
  · rintro ⟨k,v,c,hk,hc,hsize⟩
    exact ⟨k,hk,v,c,hc,hsize⟩
  · rintro ⟨k,hk,v,c,hc,hsize⟩
    exact ⟨k,v,c,hk,hc,hsize⟩

theorem two_vertex_examples :
    let m := padding 2
    HasCycleLength (flatGadget (⊤ : SimpleGraph (Fin 2)) 0 1 m) 16 ∧
    ¬ ∃ k ≥ 2, HasCycleLength (flatGadget (⊥ : SimpleGraph (Fin 2)) 0 1 m) (2^k) := by
  constructor
  · have ha : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    have hp : ha.toWalk.IsPath := ha.isPath_toWalk
    have h := (spectrum (⊤ : SimpleGraph (Fin 2)) 0 1 (m := padding 2) (l := 16)
      (by decide) (by decide) (by decide)).mpr ⟨ha.toWalk,hp,by change 16 = padding 2 + 1 + 3 * 1; decide⟩
    obtain ⟨v,c,hc,len⟩ := h
    let e := flatIso (⊤ : SimpleGraph (Fin 2)) 0 1 (padding 2)
    exact ⟨e v,c.map e.toHom,hc.map e.injective,by simpa using len⟩
  · intro h
    obtain ⟨p,_⟩ := (flat_hamilton_iff_dyadic (⊥ : SimpleGraph (Fin 2)) 0 1).mpr
      (by rw [Fintype.card_fin]; exact h)
    obtain ⟨_,h',_,_⟩ := Walk.exists_eq_cons_of_ne (by decide : (0 : Fin 2) ≠ 1) p
    exact h'

end DyadicHamilton
#print axioms DyadicHamilton.catalogue_conclusion_iff
#print axioms DyadicHamilton.two_vertex_examples
