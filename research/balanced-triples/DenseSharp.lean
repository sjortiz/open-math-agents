import DenseApproximation
import IncidenceCoverSharp

/-! Identical numerical estimates at the sharp two-sided SSE boundary. -/

namespace DenseClustering.Sharp

open IncidenceCoverGraph BalancedMeans BinaryTripleObjective IncidenceTripleObjective

def yesRows : Fin 6 → Fin 3 → Fin 6 :=
  ![![0,1,2], ![3,4,5], ![0,3,4], ![1,2,5], ![0,1,5], ![2,3,4]]

theorem yes_injective : ∀ a, Function.Injective (yesRows a) := by
  change ∀ a i j, yesRows a i = yesRows a j → i = j
  decide

theorem yes_regular : ∀ b, (occurrences yesRows b).card = 3 := by decide

theorem yes_cover : ExactCover yesRows := by
  refine ⟨{a | a = 0 ∨ a = 1}, ?_⟩
  let witness : Fin 6 → Fin 6 × Fin 3 := ![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)]
  have exists_one : ∀ r, ((witness r).1 = 0 ∨ (witness r).1 = 1) ∧
      yesRows (witness r).1 (witness r).2 = r := by decide
  have only_one : ∀ (r : Fin 6) (p : Fin 6 × Fin 3),
      ((p.1 = 0 ∨ p.1 = 1) ∧ yesRows p.1 p.2 = r) → p = witness r := by decide
  intro r
  exact ⟨witness r, exists_one r, fun p hp => only_one r p hp⟩


private theorem minimum_yes_explicit : IsLeast (Set.range (fun p : Layout 10 3 =>
    euclideanEnergy (realPoints (explicitBits (k := 10) yesRows (by decide))) p)) 60 := by
  have lower (p : Layout 10 3) : 60 ≤
      euclideanEnergy (realPoints (explicitBits (k := 10) yesRows (by decide))) p := by
    obtain ⟨es, data⟩ := exists_incidence_eq_explicit (k := 10) yesRows (by decide) yes_regular
    let labels := finLabels (c := 6) (r := 6) (k := 10) (by decide)
    let G := indexedGraph yesRows labels
    have h := energy_eq G es p 4 (fun v =>
      ((SimpleGraph.Iso.comap labels (graph yesRows)).degree_eq v).symm.trans
        (four_regular yesRows yes_regular _))
    rw [← data, h]
    have hn : (0 : ℝ) ≤ (deficit G p : ℝ) := by positivity
    simp only [Nat.cast_ofNat]
    linarith
  obtain ⟨p,hp⟩ := (exactCover_iff_explicitSSE (k := 10) yesRows (by decide)
    yes_injective yes_regular).mp yes_cover
  norm_num at hp
  exact ⟨⟨p, le_antisymm hp (lower p)⟩, fun _ ⟨a,ha⟩ => ha ▸ lower a⟩

/-- The actual unscaled Euclidean objective for an encoded instance. -/
noncomputable def sse (z : Instance) (p : Layout z.2.1 3) : ℝ :=
  euclideanEnergy (realPoints (readBits (d := z.1.length) z.1)) p

private theorem encoded_minimum (r : Fin 6 → Fin 3 → Fin 6) (a : ℝ)
    (h : IsLeast (Set.range (fun p : Layout 10 3 =>
      euclideanEnergy (realPoints (explicitBits (k := 10) r (by decide))) p)) a) :
    IsLeast (Set.range (sse (encodeInput (columns r,2)))) a := by
  have hd : (matrix (columns r)).length = 6*3+(6*3+(6*3+6)) := by
    rw [matrix,List.length_map,(table_sizes (columns r)).2]
    simp [columns]
  change IsLeast (Set.range (fun p : Layout 10 3 =>
    euclideanEnergy (realPoints (readBits (d := (matrix (columns r)).length) (matrix (columns r)))) p)) a
  rw [hd, read_matrix r (by decide)]
  exact h

theorem minimum_yes : IsLeast (Set.range (sse (encodeInput (columns yesRows,2)))) 60 :=
  encoded_minimum _ _ minimum_yes_explicit

theorem minimum_no : IsLeast (Set.range
    (sse (encodeInput (columns IncidenceCoverGraph.Sharp.rows,2)))) (60 + 4/3) :=
  encoded_minimum _ _ IncidenceCoverGraph.Sharp.optimum

/-- At the closed two-sided error boundary, both instances admit the same report. -/
theorem common_estimate :
    ∃ u : ℝ, |u - 60| ≤ 2/3 ∧ |u - (60 + 4/3)| ≤ 2/3 := by
  refine ⟨60 + 2/3, ?_, ?_⟩ <;> norm_num

/-- At strict two-sided error, the midpoint separates those two optima. -/
theorem strict_midpoint {u : ℝ} :
    (|u - 60| < 2/3 → u < 60 + 2/3) ∧
    (|u - (60 + 4/3)| < 2/3 → 60 + 2/3 < u) := by
  constructor
  · intro h
    have h' := (abs_lt.mp h).2
    linarith
  · intro h
    have h' := (abs_lt.mp h).1
    linarith

private theorem total_eq_encode (r : Fin 6 → Fin 3 → Fin 6)
    (inj : ∀ c, Function.Injective (r c)) (reg : ∀ b, (occurrences r b).card = 3) :
    totalMatrix (columns r,2) = encodeInput (columns r,2) := by
  have shape := (Shape.representation_iff (columns r) 2).mpr ⟨r,inj,List.Perm.refl _⟩
  have regularity := (regular_iff_occurrences r (columns r) (List.Perm.refl _)).mpr reg
  have h : regularShape (columns r,2) = true := by simp [regularShape,shape,regularity]
  exact if_pos h

/-- The public size metadata consists of the coordinate count, point count, cluster count,
and threshold in score units. -/
def publicSize (z : Instance) : ℕ × ℕ × ℕ × ℕ :=
  (z.1.length, z.2.1 * 3, z.2.1, z.2.2)

theorem publicSize_encoded (r : Fin 6 → Fin 3 → Fin 6) :
    publicSize (encodeInput (columns r,2)) = (60,30,10,184) := by
  have hd : (matrix (columns r)).length = 60 := by
    rw [matrix,List.length_map,(table_sizes (columns r)).2]
    simp [columns]
  simp [publicSize,encodeInput,hd]

private theorem accepts_yes : accepts (encodeInput (columns yesRows,2)) := by
  rw [← total_eq_encode yesRows yes_injective yes_regular, totalMatrix_correct]
  exact ⟨yesRows,List.Perm.refl _,yes_injective,yes_regular,yes_cover⟩

private theorem rejects_no : ¬ accepts (encodeInput (columns IncidenceCoverGraph.Sharp.rows,2)) := by
  rintro ⟨_,p,h⟩
  have hb := minimum_no.2 ⟨p,rfl⟩
  change 3 * sse (encodeInput (columns IncidenceCoverGraph.Sharp.rows,2)) p < 184 at h
  linarith

/-- No rule that sees only size metadata and a scalar SSE report can classify
all reports allowed by the closed two-sided error bound on these two outputs.
A procedure that reads the input coordinates is outside this statement. -/
theorem no_scalar_boundary_classifier :
    ¬ ∃ classify : (ℕ × ℕ × ℕ × ℕ) → ℝ → Bool,
      ∀ (z : Instance) (x : List Column × ℕ), totalMatrix x = z →
        ∀ opt u : ℝ, IsLeast (Set.range (sse z)) opt → |u - opt| ≤ 2/3 →
        (classify (publicSize z) u = true ↔ accepts z) := by
  rintro ⟨classify,valid⟩
  obtain ⟨u,hu,hv⟩ := common_estimate
  let noRows := IncidenceCoverGraph.Sharp.rows
  have hyes := (valid (encodeInput (columns yesRows,2)) (columns yesRows,2)
    (total_eq_encode yesRows yes_injective yes_regular) 60 u minimum_yes hu).mpr accepts_yes
  have hno := (valid (encodeInput (columns noRows,2)) (columns noRows,2)
    (total_eq_encode noRows IncidenceCoverGraph.Sharp.injective_rows
      IncidenceCoverGraph.Sharp.regular) (60+4/3) u minimum_no hv).mp
  rw [publicSize_encoded] at hyes hno
  exact rejects_no (hno hyes)

private theorem total_is_rectangular (x : List Column × ℕ) :
    ∀ a ∈ (totalMatrix x).1, a.length = (totalMatrix x).2.1*3 := by
  obtain ⟨cs,q⟩ := x
  by_cases hv : regularShape (cs,q) = true
  · have hs : Shape.valid (cs,q) = true := by
      cases hh : Shape.valid (cs,q) <;> simp_all [regularShape]
    obtain ⟨rows,_,hperm⟩ := (Shape.representation_iff cs q).mp hs
    have cn : cs.length = q*3 := by simpa [columns] using hperm.length_eq
    have hp := (table_sizes cs).1
    rw [cn] at hp
    simp only [totalMatrix,hv,if_true]
    change ∀ a ∈ matrix cs, a.length = q*5*3
    intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    rw [List.length_map,hp]
    omega
  · simp [totalMatrix,hv,invalidInstance]

/-- For every output of the total reduction, a scalar estimate with strict two-sided
error below two thirds of one SSE unit decides the original restricted-cover predicate. -/
theorem strict_total_midpoint (x : List Column × ℕ) (opt u : ℝ)
    (minimum : IsLeast (Set.range (sse (totalMatrix x))) opt) (hu : |u-opt| < 2/3) :
    u < ((totalMatrix x).2.2 : ℝ) / 3 - 2/3 ↔ restrictedCover x := by
  constructor
  · intro cut
    obtain ⟨p,hp⟩ := minimum.1
    have hl := (abs_lt.mp hu).1
    have bound : 3 * sse (totalMatrix x) p < ((totalMatrix x).2.2 : ℝ) := by linarith
    exact (totalMatrix_correct x).mp ⟨total_is_rectangular x,p,bound⟩
  · intro yes
    obtain ⟨p,hp⟩ := totalMatrix_yes_layout x yes
    have hb := minimum.2 ⟨p,rfl⟩
    have hupper := (abs_lt.mp hu).2
    change 3 * sse (totalMatrix x) p + 4 ≤ ((totalMatrix x).2.2 : ℝ) at hp
    linarith

#print axioms minimum_yes
#print axioms minimum_no
#print axioms common_estimate
#print axioms strict_midpoint
#print axioms no_scalar_boundary_classifier
#print axioms strict_total_midpoint

end DenseClustering.Sharp
