import IncidenceCoverGap

/-! A six-element exact-cover instance attaining the lower bound for negative instances. -/

namespace IncidenceCoverGraph.Sharp
open BalancedMeans IncidenceTripleObjective BinaryTripleObjective Vertex

def rows : Fin 6 → Fin 3 → Fin 6 :=
  ![![0,1,2], ![0,1,3], ![0,4,5], ![1,4,5], ![2,3,4], ![2,3,5]]

theorem injective_rows : ∀ a, Function.Injective (rows a) := by
  change ∀ a i j, rows a i = rows a j → i = j
  decide

theorem regular : ∀ b, (occurrences rows b).card = 3 := by decide

theorem no_cover : ¬ ExactCover rows := by
  rintro ⟨s,hs⟩
  obtain ⟨⟨c,i⟩,hc,_⟩ := hs 0
  have intersects : ∀ a b, ∃ i j, rows a i = rows b j := by decide
  have only (a) (ha : a ∈ s) : a = c := by
    obtain ⟨u,v,h⟩ := intersects a c
    have he := (hs (rows a u)).unique (y₁ := (a,u)) (y₂ := (c,v)) ⟨ha,rfl⟩ ⟨hc.1,h.symm⟩
    exact congrArg Prod.fst he
  have miss : ∀ a, ∃ r, ∀ j, rows a j ≠ r := by decide
  obtain ⟨r,hr⟩ := miss c
  obtain ⟨⟨a,j⟩,⟨ha,hj⟩,_⟩ := hs r
  exact hr j (only a ha ▸ hj)

def named : Fin 10 → Fin 3 → Points 6 6 :=
  ![![left 0,right 0,slot 0 0], ![left 1,right 1,slot 0 1],
    ![left 2,right 2,slot 0 2], ![left 3,right 3,slot 1 2],
    ![left 4,right 4,slot 2 1], ![left 5,right 5,slot 2 2],
    ![slot 3 0,slot 3 1,slot 3 2], ![slot 4 0,slot 4 1,slot 4 2],
    ![slot 5 0,slot 5 1,slot 5 2], ![slot 1 0,slot 1 1,slot 2 0]]

abbrev labels := finLabels (c := 6) (r := 6) (k := 10) (by decide)

noncomputable def layout : Layout 10 3 :=
  (Equiv.ofBijective (fun p : Fin 10 × Fin 3 => named p.1 p.2) (by
    constructor
    · change ∀ p q : Fin 10 × Fin 3, named p.1 p.2 = named q.1 q.2 → p = q
      decide
    · change ∀ v : Points 6 6, ∃ p : Fin 10 × Fin 3, named p.1 p.2 = v
      decide)).trans labels.symm

theorem deficit_two : deficit (indexedGraph rows labels) layout = 2 := by decide

theorem energy {d : ℕ} (edges : Fin d ≃ (indexedGraph rows labels).edgeSet) :
    euclideanEnergy (realPoints (incidenceData (indexedGraph rows labels) edges)) layout =
      60 + 4 / 3 := by
  have h := energy_eq (indexedGraph rows labels) edges layout 4 (fun v =>
    ((SimpleGraph.Iso.comap labels (graph rows)).degree_eq v).symm.trans (four_regular rows regular _))
  rw [deficit_two] at h
  convert h using 1
  norm_num

/-- The explicit 30-point instance attains the general lower bound for a negative instance. -/
theorem optimum : IsLeast (Set.range (fun p : Layout 10 3 =>
    euclideanEnergy (realPoints (explicitBits (k := 10) rows (by decide))) p)) (60 + 4 / 3) := by
  constructor
  · refine ⟨layout, ?_⟩
    obtain ⟨edges, bits⟩ := exists_incidence_eq_explicit (k := 10) rows (by decide) regular
    rw [← bits]
    exact energy edges
  · rintro _ ⟨p, rfl⟩
    convert no_cover_energy_gap (k := 10) rows (by decide) injective_rows regular no_cover p using 1
    norm_num

end IncidenceCoverGraph.Sharp
#print axioms IncidenceCoverGraph.Sharp.optimum
#print axioms IncidenceCoverGraph.Sharp.no_cover
#print axioms IncidenceCoverGraph.Sharp.deficit_two
#print axioms IncidenceCoverGraph.Sharp.energy
