import Templates
import G52

/-! Match both finite incidence tables against the Petersen graph and the 52-vertex
graph in the upstream disproof of Jaeger's conjecture. -/
open OMA.PetersenDisproof
open SimpleGraph
namespace TriangleTransfer
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def endpointsGraph {n m : ℕ} (endpoints : Fin m → Fin n × Fin n) :
    Graph (Fin n) (Fin m) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = (endpoints e).1 ∧ y = (endpoints e).2) ∨
    (x = (endpoints e).2 ∧ y = (endpoints e).1)
  isLink_symm := by
    intro e he
    exact ⟨fun _ _ h => by tauto⟩
  eq_or_eq_of_isLink_of_isLink := by rintro _ _ _ _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) h <;> tauto
  edge_mem_iff_exists_isLink := by
    intro e
    exact ⟨fun _ => ⟨(endpoints e).1, (endpoints e).2, Or.inl ⟨rfl,rfl⟩⟩,
      fun _ => Set.mem_univ _⟩
  left_mem_of_isLink := by intro e x y h; exact Set.mem_univ _

private theorem incident_iff {n m : ℕ} (E : Fin m → Fin n × Fin n) (v : Fin n) (e : Fin m) :
    e ∈ (endpointsGraph E).incidenceSet v ↔ v = (E e).1 ∨ v = (E e).2 := by
  change (∃ y, (v = (E e).1 ∧ y = (E e).2) ∨ (v = (E e).2 ∧ y = (E e).1)) ↔ _
  constructor
  · rintro ⟨y,hy⟩; tauto
  · rintro (h | h)
    · exact ⟨(E e).2, Or.inl ⟨h,rfl⟩⟩
    · exact ⟨(E e).1, Or.inr ⟨h,rfl⟩⟩

def g52Ends (e : Fin 78) : Fin 52 × Fin 52 :=
  OMA.PetersenDisproof.graphEdges[e.val]'(by
    have len : graphEdges.length = 78 := by decide
    rw [len]; exact e.isLt)

def g52Graph : Graph (Fin 52) (Fin 78) := endpointsGraph g52Ends

theorem g52_incidence : ∀ (v : Fin 52) (e : Fin 78),
    e ∈ g52Star v ↔ v = (g52Ends e).1 ∨ v = (g52Ends e).2 := by decide +kernel

theorem g52_identification (u v : Fin 52) :
    g52Graph.Adj u v ↔ G52.Adj u v := by
  change (∃ e, g52Graph.IsLink e u v) ↔ _
  have h : ∀ x y : Fin 52,
      (∃ e : Fin 78, (x = (g52Ends e).1 ∧ y = (g52Ends e).2) ∨
        (x = (g52Ends e).2 ∧ y = (g52Ends e).1)) ↔ G52.Adj x y := by decide +kernel
  exact h u v

theorem g52_identity_coloring : HasStarMap g52Graph g52Star := by
  refine ⟨id, id, fun v _ => ⟨?_, Function.injective_id.injOn⟩⟩
  rw [Set.image_id]
  ext e
  exact (incident_iff g52Ends v e).trans (g52_incidence v e).symm

theorem g52_actual_zero :
    ∃ J, IsParityCover g52Graph J ∧
      (∀ i, ∀ v ∈ g52Graph.vertexSet, OMA.S_arxiv_2504_19201.degreeIn g52Graph (J i) v = 1) ∧
      {v : Fin 52 | ∃ i, OMA.S_arxiv_2504_19201.degreeIn g52Graph (J i) v = 3} = ∅ :=
  g52_four_matchings g52Graph g52_identity_coloring

private def petV : Fin 10 → PetersenVertex :=
  ![⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{1, 2}, by decide⟩, ⟨{0, 3}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{2, 3}, by decide⟩, ⟨{0, 4}, by decide⟩, ⟨{1, 4}, by decide⟩, ⟨{2, 4}, by decide⟩, ⟨{3, 4}, by decide⟩]

private def petEnds : Fin 15 → Fin 10 × Fin 10 :=
  ![(0, 5), (0, 8), (0, 9), (1, 4), (1, 7), (1, 9), (2, 3), (2, 6), (2, 9), (3, 7), (3, 8), (4, 6), (4, 8), (5, 6), (5, 7)]

private def petEdge (e : Fin 15) : Sym2 PetersenVertex := s(petV (petEnds e).1, petV (petEnds e).2)

theorem pet_all_vertices : ∀ v : PetersenVertex, ∃ i, petV i = v := by decide +kernel

theorem pet_edge_injective : Function.Injective petEdge := by
  change ∀ a b : Fin 15, petEdge a = petEdge b → a = b
  decide +kernel

theorem pet_identification : ∀ v : Fin 10,
    (petersenStar v).image petEdge = petersenGraph.incidenceFinset (petV v) := by decide +kernel

/-- The registered multigraph interface applied to the Petersen edges. -/
def petGraph : Graph (Fin 10) (Fin 15) := endpointsGraph petEnds

lemma pet_inc (v : Fin 10) : petGraph.incidenceSet v = ↑(petersenStar v) := by
  have edges : ∀ (w : Fin 10) (e : Fin 15),
      e ∈ petersenStar w ↔ w = (petEnds e).1 ∨ w = (petEnds e).2 := by decide +kernel
  ext e
  exact (incident_iff petEnds v e).trans (edges v e).symm

end TriangleTransfer
#print axioms TriangleTransfer.g52_identification
#print axioms TriangleTransfer.g52_actual_zero
#print axioms TriangleTransfer.pet_identification
