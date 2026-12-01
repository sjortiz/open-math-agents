import IncidenceCoverLayout
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace IncidenceCoverGraph

variable {c r k : ℕ}
abbrev Points (c r : ℕ) := Vertex (Fin c) (Fin r)
variable (row : Fin c → Fin 3 → Fin r)

def finLabels (balance : c * 3 + (r + r) = k * 3) : Fin (k * 3) ≃ Points c r :=
  let e : ((Fin c × Fin 3) ⊕ (Fin r ⊕ Fin r)) ≃ Points c r := {
    toFun := fun | .inl (a,i) => .slot a i | .inr (.inl b) => .left b | .inr (.inr b) => .right b
    invFun := fun | .slot a i => .inl (a,i) | .left b => .inr (.inl b) | .right b => .inr (.inr b)
    left_inv := by rintro (⟨_,_⟩|(_|_)) <;> rfl
    right_inv := by rintro (⟨_,_⟩|⟨_⟩|⟨_⟩) <;> rfl }
  (finCongr balance.symm).trans (finSumFinEquiv.symm.trans
    ((Equiv.sumCongr finProdFinEquiv.symm finSumFinEquiv.symm).trans e))

theorem indexed_edge_count (balance : c * 3 + (r + r) = k * 3)
    (reg : ∀ b, (occurrences row b).card = 3) :
    (indexedGraph row (finLabels balance)).edgeFinset.card = 6 * k := by
  let G := indexedGraph row (finLabels balance)
  have deg (v) : G.degree v = 4 :=
    ((SimpleGraph.Iso.comap (finLabels balance) (graph row)).degree_eq v).symm.trans
      (four_regular row reg _)
  have h := G.sum_degrees_eq_twice_card_edges
  simp [deg] at h
  change G.edgeFinset.card = _
  omega


/-- Three edge families indexed by slots, followed by one edge per row. -/
abbrev EdgeName (c r : ℕ) := (Fin c × Fin 3) ⊕ ((Fin c × Fin 3) ⊕ ((Fin c × Fin 3) ⊕ Fin r))

def edgeNames : Fin (c*3 + (c*3 + (c*3 + r))) ≃ EdgeName c r :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm
      (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))))))

def endpoints : EdgeName c r → Points c r × Points c r
  | .inl (a,i) => (.slot a i, .slot a (i+1))
  | .inr (.inl (a,i)) => (.slot a i, .left (row a i))
  | .inr (.inr (.inl (a,i))) => (.slot a i, .right (row a i))
  | .inr (.inr (.inr b)) => (.left b, .right b)

private theorem endpoints_adj (n : EdgeName c r) :
    (graph row).Adj (endpoints row n).1 (endpoints row n).2 := by
  rcases n with ⟨a,i⟩ | (⟨a,i⟩ | (⟨a,i⟩ | b))
  · exact ⟨rfl, by fin_cases i <;> decide⟩
  all_goals rfl

private theorem endpoints_unique {x y : EdgeName c r}
    (h : s((endpoints row x).1, (endpoints row x).2) =
      s((endpoints row y).1, (endpoints row y).2)) : x = y := by
  rcases x with ⟨a,i⟩ | (⟨a,i⟩ | (⟨a,i⟩ | b)) <;>
    rcases y with ⟨a',j⟩ | (⟨a',j⟩ | (⟨a',j⟩ | b')) <;>
    simp [endpoints] at * <;> try grind

variable (balance : c * 3 + (r+r) = k * 3)

private def namedEdge (n : EdgeName c r) : (indexedGraph row (finLabels balance)).edgeSet :=
  let e := (finLabels balance).symm
  ⟨s(e (endpoints row n).1, e (endpoints row n).2), by
    change (graph row).Adj (finLabels balance (e _)) (finLabels balance (e _))
    simpa [e] using endpoints_adj row n⟩

private theorem named_inj : Function.Injective (namedEdge row balance) := by
  intro a b h
  apply endpoints_unique row
  have h' := congrArg Subtype.val h
  rw [Sym2.eq_iff]
  simpa only [namedEdge, Sym2.eq_iff, Equiv.apply_eq_iff_eq] using h'

/-- Each bit tests the point against the two endpoints decoded from the coordinate. -/
def explicitBits (a : Fin (c*3 + (c*3 + (c*3 + r)))) (v : Fin (k*3)) : Bool :=
  let e := endpoints row (edgeNames a)
  let x := finLabels balance v
  decide (x = e.1 ∨ x = e.2)


private theorem regular_counts (reg : ∀ b, (occurrences row b).card = 3) : c = r := by
  have h : (Finset.univ : Finset (Fin c × Fin 3)).card = ∑ b, (occurrences row b).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun p : Fin c × Fin 3 => row p.1 p.2) (by simp)
  simp [reg] at h
  omega

open BalancedMeans BinaryTripleObjective IncidenceTripleObjective

/-- The computable endpoint table is the graph incidence matrix in a bijective edge order. -/
theorem exists_incidence_eq_explicit (reg : ∀ b, (occurrences row b).card = 3) :
    ∃ edges : Fin (c*3 + (c*3 + (c*3 + r))) ≃ (indexedGraph row (finLabels balance)).edgeSet,
      incidenceData (indexedGraph row (finLabels balance)) edges = explicitBits row balance := by
  let G := indexedGraph row (finLabels balance)
  have hc : Fintype.card (EdgeName c r) = Fintype.card G.edgeSet := by
    have h := indexed_edge_count row balance reg
    have hr := regular_counts row reg
    change G.edgeFinset.card = _ at h
    rw [SimpleGraph.edgeFinset_card] at h
    rw [h]
    simp only [EdgeName, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  let idx := Equiv.ofBijective (namedEdge row balance)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨named_inj row balance, hc⟩)
  let edges := edgeNames.trans idx
  have bits : incidenceData G edges = explicitBits row balance := by
    funext a v
    unfold incidenceData explicitBits
    apply decide_eq_decide.mpr
    rw [G.mem_incidenceFinset, G.edge_mem_incidenceSet_iff]
    change v ∈ s((finLabels balance).symm _, (finLabels balance).symm _) ↔ _
    simp [Equiv.eq_symm_apply]
  exact ⟨edges, bits⟩

theorem exactCover_iff_explicitSSE
    (inj : ∀ a, Function.Injective (row a)) (reg : ∀ b, (occurrences row b).card = 3) :
    ExactCover row ↔ ∃ p : Layout k 3,
      euclideanEnergy (realPoints (explicitBits row balance)) p ≤ 6 * k := by
  obtain ⟨edges,bits⟩ := exists_incidence_eq_explicit row balance reg
  rw [← bits]
  exact exactCover_iff_energy_le row (finLabels balance) edges inj reg

#print axioms exactCover_iff_explicitSSE

end IncidenceCoverGraph
