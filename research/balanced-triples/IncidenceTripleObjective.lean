import BinaryTripleObjective
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Edge-incidence coordinates turn the adjacency deficit of each triple layout
of a regular simple graph into its exact binary squared-error cost. -/

namespace IncidenceTripleObjective

open BalancedMeans BinaryTripleObjective
open scoped BigOperators

variable {k d : ℕ} (G : SimpleGraph (Fin (k * 3))) [DecidableRel G.Adj]

/-- One binary coordinate for each edge, with a one at each endpoint. -/
def incidenceData (edges : Fin d ≃ G.edgeSet) : Fin d → Fin (k * 3) → Bool :=
  fun a v => decide ((edges a : Sym2 (Fin (k * 3))) ∈ G.incidenceFinset v)

omit [DecidableRel G.Adj] in
private theorem sum_edge_bits (edges : Fin d ≃ G.edgeSet)
    (s : Finset (Sym2 (Fin (k * 3)))) (hs : ∀ e ∈ s, e ∈ G.edgeSet) :
    (∑ a, if (edges a : Sym2 (Fin (k * 3))) ∈ s then (1 : ℝ) else 0) = s.card := by
  rw [Finset.sum_boole]
  let embed : Fin d ↪ Sym2 (Fin (k * 3)) :=
    edges.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hm : (Finset.univ.filter
      (fun a => (edges a : Sym2 (Fin (k * 3))) ∈ s)).map embed = s := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro he
      obtain ⟨a, ha⟩ := edges.surjective ⟨e, hs e he⟩
      exact ⟨a, by simpa only [ha] using he, congrArg Subtype.val ha⟩
  rw [← Finset.card_map embed, hm]

private theorem sum_incidence (edges : Fin d ≃ G.edgeSet) (u : Fin (k * 3)) :
    (∑ a, if (edges a : Sym2 (Fin (k * 3))) ∈ G.incidenceFinset u then (1 : ℝ) else 0) =
      G.degree u := by
  rw [sum_edge_bits G edges, G.card_incidenceFinset_eq_degree]
  intro e he
  exact G.incidenceSet_subset u ((G.mem_incidenceFinset u e).mp he)

private theorem sum_common (edges : Fin d ≃ G.edgeSet) {u v : Fin (k * 3)} (hne : u ≠ v) :
    (∑ a, if (edges a : Sym2 (Fin (k * 3))) ∈ G.incidenceFinset u ∩ G.incidenceFinset v
        then (1 : ℝ) else 0) = if G.Adj u v then 1 else 0 := by
  rw [sum_edge_bits G edges]
  · by_cases h : G.Adj u v
    · have hi : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u, v)} := by
        apply Finset.coe_injective
        simpa only [Finset.coe_inter, G.coe_incidenceFinset, Finset.coe_singleton] using
          G.incidenceSet_inter_incidenceSet_of_adj h
      simp [hi, h]
    · have hi : G.incidenceFinset u ∩ G.incidenceFinset v = ∅ := by
        apply Finset.coe_injective
        simpa only [Finset.coe_inter, G.coe_incidenceFinset, Finset.coe_empty] using
          G.incidenceSet_inter_incidenceSet_of_not_adj h hne
      simp [hi, h]
  · intro e he
    exact G.incidenceSet_subset u ((G.mem_incidenceFinset u e).mp (Finset.mem_inter.mp he).1)

private theorem pair_disagreements (edges : Fin d ≃ G.edgeSet)
    {u v : Fin (k * 3)} (hne : u ≠ v) :
    (∑ a, if incidenceData G edges a u != incidenceData G edges a v
      then (1 : ℝ) else 0) = (G.degree u : ℝ) + G.degree v - 2 * (if G.Adj u v then 1 else 0) := by
  have h (a : Fin d) :
      (if incidenceData G edges a u != incidenceData G edges a v then (1 : ℝ) else 0) =
        (if (edges a : Sym2 (Fin (k * 3))) ∈ G.incidenceFinset u then 1 else 0) +
        (if (edges a : Sym2 (Fin (k * 3))) ∈ G.incidenceFinset v then 1 else 0) -
        2 * (if (edges a : Sym2 (Fin (k * 3))) ∈ G.incidenceFinset u ∩ G.incidenceFinset v
          then 1 else 0) := by
    by_cases hu : (edges a : Sym2 (Fin (k * 3))) ∈ G.incidenceFinset u <;>
    by_cases hv : (edges a : Sym2 (Fin (k * 3))) ∈ G.incidenceFinset v <;>
      norm_num [incidenceData, hu, hv, Finset.mem_inter]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_incidence, sum_common G edges hne]

private def missingPairs (p : Layout k 3) (i : Fin k) : ℕ :=
  (if G.Adj (p (i, 0)) (p (i, 1)) then 0 else 1) +
  (if G.Adj (p (i, 0)) (p (i, 2)) then 0 else 1) +
  (if G.Adj (p (i, 1)) (p (i, 2)) then 0 else 1)

/-- Count nonedges in the supplied partition into triples. -/
def deficit (p : Layout k 3) : ℕ := ∑ i, missingPairs G p i

private theorem layout_ne (p : Layout k 3) (i : Fin k) {j l : Fin 3} (h : j ≠ l) :
    p (i, j) ≠ p (i, l) := fun he => h (congrArg Prod.snd (p.injective he))

/-- On a regular graph, the energy exceeds the triangle-partition threshold
by two thirds of the number of missing within-triple adjacencies. -/
theorem energy_eq (edges : Fin d ≃ G.edgeSet) (p : Layout k 3)
    (r : ℕ) (hreg : ∀ v, G.degree v = r) :
    euclideanEnergy (realPoints (incidenceData G edges)) p =
      2 * (r - 1 : ℝ) * k + 2 * (deficit G p : ℝ) / 3 := by
  have hp := scaled_energy_eq_pairCount (incidenceData G edges) p
  simp only [pairCount, Nat.cast_sum] at hp
  rw [Finset.sum_comm] at hp
  have hb (u v : Fin (k * 3)) (h : u ≠ v) :
      (∑ a, if incidenceData G edges a u != incidenceData G edges a v
      then (1 : ℝ) else 0) =
        2 * (r - 1 : ℝ) + 2 * (if G.Adj u v then 0 else 1) := by
    rw [pair_disagreements G edges h, hreg, hreg]
    split <;> ring
  have hi (i : Fin k) :
      (∑ a, disagreements (incidenceData G edges a (p (i, 0)))
        (incidenceData G edges a (p (i, 1))) (incidenceData G edges a (p (i, 2))) : ℝ)
        = 6 * (r - 1 : ℝ) + 2 * (missingPairs G p i : ℝ) := by
    simp only [disagreements, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
      Finset.sum_add_distrib]
    rw [hb _ _ (layout_ne p i (by decide : (0 : Fin 3) ≠ 1)),
      hb _ _ (layout_ne p i (by decide : (0 : Fin 3) ≠ 2)),
      hb _ _ (layout_ne p i (by decide : (1 : Fin 3) ≠ 2))]
    simp only [missingPairs, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
    ring
  simp only [hi, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, deficit, Nat.cast_sum] at hp ⊢
  linarith

/-- The exact SSE threshold comparison is equivalent to an integer bound on the
number of missing within-triple edges. -/
theorem energy_le_iff (edges : Fin d ≃ G.edgeSet) (p : Layout k 3)
    (r : ℕ) (hreg : ∀ v, G.degree v = r) (budget : ℕ) :
    euclideanEnergy (realPoints (incidenceData G edges)) p ≤
      2 * (r - 1 : ℝ) * k + 2 * (budget : ℝ) / 3 ↔ deficit G p ≤ budget := by
  rw [energy_eq G edges p r hreg]
  have hc : ((deficit G p : ℝ) ≤ budget) ↔ deficit G p ≤ budget := by exact_mod_cast Iff.rfl
  rw [← hc]
  constructor <;> intro h <;> linarith

/-- A layout has zero deficit exactly when its triples partition the graph
into triangles. -/
theorem deficit_eq_zero_iff (p : Layout k 3) :
    deficit G p = 0 ↔ ∀ i, G.Adj (p (i, 0)) (p (i, 1)) ∧
      G.Adj (p (i, 0)) (p (i, 2)) ∧ G.Adj (p (i, 1)) (p (i, 2)) := by
  simp only [deficit, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    Finset.mem_univ, true_implies, missingPairs, Nat.add_eq_zero_iff]
  apply forall_congr'
  intro i
  by_cases h01 : G.Adj (p (i, 0)) (p (i, 1)) <;>
  by_cases h02 : G.Adj (p (i, 0)) (p (i, 2)) <;>
  by_cases h12 : G.Adj (p (i, 1)) (p (i, 2)) <;> simp [h01, h02, h12]

/-- An incidence-vector clustering instance meets the baseline threshold
if and only if the regular graph admits a triangle partition. -/
theorem exists_energy_le_iff (edges : Fin d ≃ G.edgeSet)
    (r : ℕ) (hreg : ∀ v, G.degree v = r) :
    (∃ p : Layout k 3, euclideanEnergy (realPoints (incidenceData G edges)) p ≤
      2 * (r - 1 : ℝ) * k) ↔
    ∃ p : Layout k 3, ∀ i, G.Adj (p (i, 0)) (p (i, 1)) ∧
      G.Adj (p (i, 0)) (p (i, 2)) ∧ G.Adj (p (i, 1)) (p (i, 2)) := by
  apply exists_congr
  intro p
  simpa using (energy_le_iff G edges p r hreg 0).trans
    (Nat.le_zero.trans (deficit_eq_zero_iff G p))

#print axioms energy_eq
#print axioms energy_le_iff
#print axioms exists_energy_le_iff

end IncidenceTripleObjective
