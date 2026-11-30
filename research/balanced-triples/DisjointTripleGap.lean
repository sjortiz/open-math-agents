import Mathlib

/-! Restricting a partition into triples to one component leaves complete triples,
singletons, and pairs. We prove that any restriction of charge at most two
rounds into a genuine local partition of no larger defect. -/
namespace DisjointTripleGap

variable {V : Type*}

abbrev Triple (V : Type*) := V × V × V

def vertices (t : Triple V) : List V := [t.1, t.2.1, t.2.2]

def pairVertices (t : V × V) : List V := [t.1, t.2]

/-- Count missing pairwise adjacencies; the argument is the undirected edge test. -/
def miss (edge : V → V → Bool) (a b : V) : ℕ := if edge a b then 0 else 1

def defect (edge : V → V → Bool) (t : Triple V) : ℕ :=
  miss edge t.1 t.2.1 + miss edge t.1 t.2.2 + miss edge t.2.1 t.2.2

/-- Vertices minus retained graph edges, split into the three fragment sizes. -/
def charge (edge : V → V → Bool) (full : List (Triple V)) (singles : List V)
    (pairs : List (V × V)) : ℕ :=
  (full.map (defect edge)).sum + singles.length + pairs.length +
    (pairs.map (fun p => miss edge p.1 p.2)).sum

/-- The rounded layout contains exactly the original vertices in the displayed
order. Thus a duplicate-free input stays duplicate-free. -/
theorem round_low_charge (edge : V → V → Bool) (full : List (Triple V))
    (singles : List V) (pairs : List (V × V))
    (divisible : 3 ∣ singles.length + 2 * pairs.length)
    (low : charge edge full singles pairs ≤ 2) :
    ∃ groups : List (Triple V),
      groups.flatMap vertices = full.flatMap vertices ++ (singles ++ pairs.flatMap pairVertices) ∧
      (groups.map (defect edge)).sum ≤ charge edge full singles pairs := by
  have small : singles.length + pairs.length ≤ 2 := by unfold charge at low; omega
  have shape : (singles.length = 0 ∧ pairs.length = 0) ∨
      (singles.length = 1 ∧ pairs.length = 1) := by omega
  rcases shape with ⟨hs, hp⟩ | ⟨hs, hp⟩
  · have s : singles = [] := List.length_eq_zero_iff.mp hs
    have p : pairs = [] := List.length_eq_zero_iff.mp hp
    subst singles; subst pairs
    exact ⟨full, by simp, by simp [charge]⟩
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hs
    obtain ⟨⟨a,b⟩, rfl⟩ := List.length_eq_one_iff.mp hp
    refine ⟨full ++ [(x,a,b)], by simp [vertices, pairVertices], ?_⟩
    simp [charge, defect, miss]
    split_ifs <;> omega

/-- Each copy whose complete local layouts have defect at least three must
already incur charge three in every global layout, including crossing triples. -/
theorem component_floor (edge : V → V → Bool) (full : List (Triple V))
    (singles : List V) (pairs : List (V × V))
    (divisible : 3 ∣ singles.length + 2 * pairs.length)
    (localFloor : ∀ groups : List (Triple V),
      groups.flatMap vertices = full.flatMap vertices ++ (singles ++ pairs.flatMap pairVertices) →
      3 ≤ (groups.map (defect edge)).sum) :
    3 ≤ charge edge full singles pairs := by
  by_contra! h
  obtain ⟨g, hverts, hcost⟩ := round_low_charge edge full singles pairs divisible (by omega)
  have := localFloor g hverts
  omega

/-- Componentwise rounding gives a linear floor, independently of how many
global triples crossed component boundaries. -/
theorem replicated_floor {ι : Type*} [Fintype ι] (edge : ι → V → V → Bool)
    (full : ι → List (Triple V)) (singles : ι → List V) (pairs : ι → List (V × V))
    (divisible : ∀ i, 3 ∣ (singles i).length + 2 * (pairs i).length)
    (localFloor : ∀ i (groups : List (Triple V)),
      groups.flatMap vertices = (full i).flatMap vertices ++
        (singles i ++ (pairs i).flatMap pairVertices) →
      3 ≤ (groups.map (defect (edge i))).sum) :
    3 * Fintype.card ι ≤ ∑ i, charge (edge i) (full i) (singles i) (pairs i) := by
  calc
    _ = ∑ _ : ι, 3 := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun i _ =>
      component_floor (edge i) (full i) (singles i) (pairs i) (divisible i) (localFloor i))

#print axioms replicated_floor
#print axioms round_low_charge
#print axioms component_floor

end DisjointTripleGap
