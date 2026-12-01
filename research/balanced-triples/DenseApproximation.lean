import TotalClustering

/-! Transfer from additive approximation of the scaled objective to restricted exact cover. -/

namespace DenseClustering

open Computability Turing BitstringEncoding ComplexityTheory PolyTimeSqrtH4Proof
open IncidenceCoverGraph BalancedMeans BinaryTripleObjective

/-- Three times the SSE, so one score unit is one third of one SSE unit. -/
noncomputable def scaledScore (z : Instance) (p : Layout z.2.1 3) : ℝ :=
  3 * euclideanEnergy (realPoints (readBits (d := z.1.length) z.1)) p

private theorem yes_layout (q : ℕ) (rows : Fin (q*3) → Fin 3 → Fin (q*3))
    (cs : List Column) (order : cs.Perm (columns rows))
    (inj : ∀ c, Function.Injective (rows c)) (reg : ∀ b, (occurrences rows b).card = 3)
    (yes : ExactCover rows) :
    ∃ p : Layout (encodeInput (cs,q)).2.1 3, scaledScore (encodeInput (cs,q)) p ≤ (q*90 : ℕ) := by
  have balance : q*3*3+(q*3+q*3) = q*5*3 := by omega
  have cn : (columns rows).length = q*3 := by simp [columns]
  obtain ⟨hp,he⟩ := table_sizes (columns rows)
  rw [cn] at hp he
  obtain ⟨σ,π,h⟩ := bits_permute order.symm
    (show (edges (columns rows)).length = q*3*3+(q*3*3+(q*3*3+q*3)) by omega)
    (show (points (columns rows)).length = q*5*3 by omega)
  obtain ⟨p,hp⟩ := (exactCover_iff_explicitSSE rows balance inj reg).mp yes
  have henergy := energy_reindex _ _ σ π h p
  rw [read_matrix rows balance] at henergy
  have dim : (matrix cs).length = q*3*3+(q*3*3+(q*3*3+q*3)) := by
    obtain ⟨_, hcs⟩ := table_sizes cs
    rw [matrix, List.length_map,hcs,order.length_eq,cn]
    omega
  refine ⟨p.trans π, ?_⟩
  change 3 * euclideanEnergy (realPoints (readBits (d := (matrix cs).length) (matrix cs)))
    (p.trans π) ≤ ((q*90 : ℕ) : ℝ)
  rw [dim, ← henergy]
  push_cast at hp ⊢
  linarith

theorem totalMatrix_yes_layout (x : List Column × ℕ) (yes : restrictedCover x) :
    ∃ p : Layout (totalMatrix x).2.1 3,
      scaledScore (totalMatrix x) p + 4 ≤ ((totalMatrix x).2.2 : ℝ) := by
  obtain ⟨cs,q⟩ := x
  obtain ⟨rows,perm,inj,reg,cover⟩ := yes
  have hv := (Shape.representation_iff cs q).mpr ⟨rows,inj,perm⟩
  have hr := (regular_iff_occurrences rows cs perm).mpr reg
  have hshape : regularShape (cs,q) = true := by simp [regularShape,hv,hr]
  have htotal : totalMatrix (cs,q) = encodeInput (cs,q) := if_pos hshape
  rw [htotal]
  obtain ⟨p,hp⟩ := yes_layout q rows cs perm inj reg cover
  refine ⟨p, ?_⟩
  change scaledScore (encodeInput (cs,q)) p + 4 ≤ ((q*90+4 : ℕ) : ℝ)
  push_cast at hp ⊢
  linarith

private theorem totalMatrix_rectangular (x : List Column × ℕ) :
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

/-- A polynomial-time numerical estimate transfers to an exact decision procedure.
The guarantee is required only on outputs of the total reduction. The estimate
must dominate the score of some feasible layout and be strictly less than
four score units above every feasible score. -/
theorem additive_solver_transfer (U : Instance → ℕ) (time : IsPolyTime U)
    (feasible : ∀ x, ∃ p : Layout (totalMatrix x).2.1 3,
      scaledScore (totalMatrix x) p ≤ (U (totalMatrix x) : ℝ))
    (accuracy : ∀ x (p : Layout (totalMatrix x).2.1 3),
      (U (totalMatrix x) : ℝ) < scaledScore (totalMatrix x) p + 4) :
    ∃ f : List Column × ℕ → Bool, IsPolyTime f ∧ ∀ x, f x = true ↔ restrictedCover x := by
  let f (x : List Column × ℕ) :=
    decide (U (totalMatrix x) + 1 ≤ (totalMatrix x).2.2)
  have u := isPolyTime_comp totalMatrix_time time
  have succ := isPolyTime_comp (isPolyTime_pair u (isPolyTime_const 1)) isPolyTime_addNat
  have threshold : IsPolyTime (fun x => (totalMatrix x).2.2) :=
    isPolyTime_comp (isPolyTime_comp totalMatrix_time isPolyTime_snd) isPolyTime_snd
  have solver := isPolyTime_comp (isPolyTime_pair succ threshold) isPolyTime_leNat
  refine ⟨f, solver, fun x => ?_⟩
  simp only [f, decide_eq_true_eq, Nat.add_one_le_iff]
  constructor
  · intro lt
    obtain ⟨p,hp⟩ := feasible x
    apply (totalMatrix_correct x).mp
    exact ⟨totalMatrix_rectangular x,p,hp.trans_lt (by exact_mod_cast lt)⟩
  · intro yes
    obtain ⟨p,hp⟩ := totalMatrix_yes_layout x yes
    have lt := (accuracy x p).trans_le hp
    exact_mod_cast lt

#print axioms totalMatrix_yes_layout
#print axioms additive_solver_transfer

end DenseClustering
