import IncidenceCoverRegular
import IncidenceTripleObjective

namespace IncidenceCoverGraph

open BalancedMeans BinaryTripleObjective IncidenceTripleObjective

variable {V : Type*} {k : ℕ} (G : SimpleGraph V)

private def good (q : Fin 3 → V) :=
  G.Adj (q 0) (q 1) ∧ G.Adj (q 0) (q 2) ∧ G.Adj (q 1) (q 2)

private theorem triangle_iff {t : Set V} :
    Triangle G t ↔ ∃ q : Fin 3 → V, good G q ∧ Set.range q = t := by
  constructor
  · rintro ⟨x,y,z,hxy,hyz,hzx,rfl⟩
    refine ⟨![x,y,z], ⟨hxy,hzx.symm,hyz⟩, ?_⟩
    ext v
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_succ]
    simp [eq_comm]
  · rintro ⟨q, ⟨hxy,hxz,hyz⟩,rfl⟩
    refine ⟨q 0,q 1,q 2,hxy,hyz,hxz.symm,?_⟩
    ext v
    simp [Fin.exists_fin_succ, eq_comm]

private theorem good_injective {q : Fin 3 → V} (h : good G q) : Function.Injective q := by
  obtain ⟨a,b,c⟩ := h
  intro i j hij
  have ha := a.ne
  have hb := b.ne
  have hc := c.ne
  fin_cases i <;> fin_cases j <;> simp_all

theorem partition_iff_indexed [Fintype V] (hcard : Fintype.card V = k * 3) :
    Partition G ↔ ∃ p : (Fin k × Fin 3) ≃ V, ∀ i, good G (fun j => p (i,j)) := by
  classical
  constructor
  · rintro ⟨F,hF,hcov⟩
    choose q hq using fun t : F => (triangle_iff G).mp (hF t t.property)
    let f (p : F × Fin 3) := q p.1 p.2
    have hmem (t : F) (j) : q t j ∈ t.val := (hq t).2 ▸ Set.mem_range_self j
    have bij : Function.Bijective f := by
      constructor
      · rintro ⟨t,i⟩ ⟨s,j⟩ eq
        change q t i = q s j at eq
        have ht : t = s := Subtype.ext ((hcov (q t i)).unique ⟨t.property,hmem t i⟩
          ⟨s.property,eq ▸ hmem s j⟩)
        subst s
        exact Prod.ext rfl (good_injective G (hq t).1 eq)
      · intro v
        obtain ⟨t, ⟨ht,hv⟩, _⟩ := hcov v
        let s : F := ⟨t,ht⟩
        have hs : v ∈ Set.range (q s) := (hq s).2.symm ▸ hv
        obtain ⟨j,rfl⟩ := hs
        exact ⟨(s,j),rfl⟩
    let e := Equiv.ofBijective f bij
    have hc := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_fin, hcard] at hc
    let idx := (Fintype.equivFinOfCardEq (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) hc)).symm
    exact ⟨(Equiv.prodCongr idx (Equiv.refl _)).trans e, fun i => (hq (idx i)).1⟩
  · rintro ⟨p,hp⟩
    let t (i : Fin k) := Set.range fun j : Fin 3 => p (i,j)
    refine ⟨Set.range t, ?_, ?_⟩
    · rintro _ ⟨i,rfl⟩
      exact (triangle_iff G).mpr ⟨_, hp i, rfl⟩
    · intro v
      obtain ⟨⟨i,j⟩,rfl⟩ := p.surjective v
      refine ⟨t i, ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩, ?_⟩
      rintro s ⟨⟨a,rfl⟩,b,he⟩
      exact congrArg t (congrArg Prod.fst (p.injective he))


variable {C R : Type*} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]
variable (row : C → Fin 3 → R) (labels : Fin (k * 3) ≃ Vertex C R)

/-- Pull back the slot/twin graph to the point indices used by the SSE objective. -/
def indexedGraph := (graph row).comap labels

instance : DecidableRel (indexedGraph row labels).Adj :=
  fun a b => inferInstanceAs (Decidable ((graph row).Adj (labels a) (labels b)))

theorem exactCover_iff_energy_le {d : ℕ}
    (edges : Fin d ≃ (indexedGraph row labels).edgeSet)
    (inj : ∀ c, Function.Injective (row c)) (reg : ∀ r, (occurrences row r).card = 3) :
    ExactCover row ↔ ∃ p : Layout k 3,
      euclideanEnergy (realPoints (incidenceData (indexedGraph row labels) edges)) p ≤ 6 * k := by
  have hc : Fintype.card (Vertex C R) = k * 3 := by
    simpa using Fintype.card_congr labels.symm
  have deg (v) : (indexedGraph row labels).degree v = 4 :=
    ((SimpleGraph.Iso.comap labels (graph row)).degree_eq v).symm.trans
      (four_regular row reg (labels v))
  rw [← partition_iff_exactCover row inj, partition_iff_indexed _ hc]
  have h := exists_energy_le_iff (indexedGraph row labels) edges 4 deg
  norm_num at h
  rw [h]
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p.trans labels.symm, ?_⟩
    intro i
    simpa [indexedGraph, good] using hp i
  · rintro ⟨p,hp⟩
    exact ⟨p.trans labels, hp⟩


omit [DecidableEq C] [DecidableEq R] in
theorem card_vertex : Fintype.card (Vertex C R) = 3 * Fintype.card C + 2 * Fintype.card R := by
  let e : Vertex C R ≃ (C × Fin 3) ⊕ (R ⊕ R) := {
    toFun := fun | .slot c i => .inl (c,i) | .left r => .inr (.inl r) | .right r => .inr (.inr r)
    invFun := fun | .inl (c,i) => .slot c i | .inr (.inl r) => .left r | .inr (.inr r) => .right r
    left_inv := by rintro (⟨_,_⟩|⟨_⟩|⟨_⟩) <;> rfl
    right_inv := by rintro (⟨_,_⟩|(_|_)) <;> rfl }
  rw [Fintype.card_congr e]
  simp
  omega

noncomputable def pointLabels
    (balance : 3 * Fintype.card C + 2 * Fintype.card R = k * 3) : Fin (k * 3) ≃ Vertex C R :=
  (Fintype.equivFinOfCardEq (card_vertex.trans balance)).symm

/-- The incidence observations use one binary feature for each edge. -/
noncomputable def binaryInstance
    (balance : 3 * Fintype.card C + 2 * Fintype.card R = k * 3) :=
  let G := indexedGraph row (pointLabels balance)
  incidenceData G (Fintype.equivFin G.edgeSet).symm

theorem exactCover_iff_boundedSSE
    (balance : 3 * Fintype.card C + 2 * Fintype.card R = k * 3)
    (inj : ∀ c, Function.Injective (row c)) (reg : ∀ r, (occurrences row r).card = 3) :
    ExactCover row ↔ ∃ p : Layout k 3,
      euclideanEnergy (realPoints (binaryInstance row balance)) p ≤ 6 * k :=
  exactCover_iff_energy_le row (pointLabels balance) _ inj reg

#print axioms exactCover_iff_boundedSSE

end IncidenceCoverGraph
