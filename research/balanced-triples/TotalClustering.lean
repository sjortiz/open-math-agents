import DenseClusteringShape
import DenseClusteringRegular

/-! A total reduction from restricted exact cover to a dense, balanced Euclidean decision problem. -/

namespace DenseClustering

open Computability Turing BitstringEncoding ComplexityTheory PolyTimeSqrtH4Proof
open IncidenceCoverGraph BalancedMeans BinaryTripleObjective

/-- Coordinate rows, number of clusters, and a strict threshold measured in thirds. -/
abbrev Instance := List (List Bool) × (ℕ × ℕ)

def accepts (z : Instance) : Prop :=
  (∀ a ∈ z.1, a.length = z.2.1*3) ∧
    ∃ p : Layout z.2.1 3, 3 * euclideanEnergy (realPoints (readBits (d := z.1.length) z.1)) p <
      (z.2.2 : ℝ)

def encodeInput (x : List Column × ℕ) : Instance := (matrix x.1, x.2*5, x.2*90+4)
def invalidInstance : Instance := ([],0,0)

def regularShape (x : List Column × ℕ) : Bool := if Shape.valid x then regular x.1 else false
def totalMatrix (x : List Column × ℕ) : Instance := if regularShape x then encodeInput x else invalidInstance

theorem totalMatrix_time : IsPolyTime totalMatrix := by
  have cs := isPolyTime_fst (α := List Column) (β := ℕ)
  have q := isPolyTime_snd (α := List Column) (β := ℕ)
  have mult (a : ℕ) := isPolyTime_comp (isPolyTime_pair q (isPolyTime_const a)) isPolyTime_mulNat
  have threshold := isPolyTime_comp (isPolyTime_pair (mult 90) (isPolyTime_const 4)) isPolyTime_addNat
  have valid : IsPolyTime regularShape :=
    isPolyTime_ite Shape.valid_time (isPolyTime_comp cs regular_time) (isPolyTime_const false)
  have enc : IsPolyTime encodeInput := isPolyTime_pair (isPolyTime_comp cs matrix_time)
    (isPolyTime_pair (mult 5) threshold)
  exact isPolyTime_ite valid enc (isPolyTime_const invalidInstance)

private theorem encode_accepts (q : ℕ) (rows : Fin (q*3) → Fin 3 → Fin (q*3)) (cs : List Column)
    (order : cs.Perm (columns rows)) (inj : ∀ c, Function.Injective (rows c))
    (reg : ∀ b, (occurrences rows b).card = 3) :
    accepts (encodeInput (cs,q)) ↔ ExactCover rows := by
  have input_len : cs.length = q*3 := by simpa [columns] using order.length_eq
  obtain ⟨hp,he⟩ := table_sizes cs
  rw [input_len] at hp he
  have shape : ∀ a ∈ matrix cs, a.length = q*5*3 := by
    intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    rw [List.length_map,hp]
    omega
  have dim : (matrix cs).length = q*3*3+(q*3*3+(q*3*3+q*3)) := by
    rw [matrix,List.length_map,he]
    omega
  change ((∀ a ∈ matrix cs, a.length = q*5*3) ∧
    ∃ p : Layout (q*5) 3, 3*euclideanEnergy (realPoints (readBits (d := (matrix cs).length)
      (matrix cs))) p < ((q*90+4 : ℕ):ℝ)) ↔ _
  rw [and_iff_right shape,dim]
  rw [exactCover_iff_permuted_cut q rows cs order.symm inj reg]
  apply exists_congr
  intro p
  push_cast
  constructor <;> intro bound <;> linarith

/-- The input language includes column shape, regularity, and the exact-cover witness. -/
def restrictedCover (x : List Column × ℕ) : Prop :=
  ∃ rows : Fin (x.2*3) → Fin 3 → Fin (x.2*3), x.1.Perm (columns rows) ∧
    (∀ c, Function.Injective (rows c)) ∧ (∀ b, (occurrences rows b).card = 3) ∧ ExactCover rows

private theorem invalid_rejects : ¬ accepts invalidInstance := by
  rintro ⟨_,p,h⟩
  have hn {d k : ℕ} (data : Fin d → Fin (k*3) → Bool) (layout : Layout k 3) :
      0 ≤ euclideanEnergy (realPoints data) layout := by
    unfold euclideanEnergy energy cost
    positivity
  rw [show (invalidInstance.2.2 : ℝ) = 0 by norm_num [invalidInstance]] at h
  exact (not_lt_of_ge (mul_nonneg (by norm_num) (hn _ p))) h

theorem totalMatrix_correct (x : List Column × ℕ) : accepts (totalMatrix x) ↔ restrictedCover x := by
  obtain ⟨cs,q⟩ := x
  have shape : regularShape (cs,q) = true ↔ Shape.valid (cs,q) = true ∧ regular cs = true := by
    cases h : Shape.valid (cs,q) <;> simp [regularShape,h]
  by_cases hv : regularShape (cs,q) = true
  · obtain ⟨good,regularity⟩ := shape.mp hv
    obtain ⟨r,hinj,hp⟩ := (Shape.representation_iff cs q).mp good
    have rreg := (regular_iff_occurrences r cs hp).mp regularity
    simp only [totalMatrix,hv,if_true]
    constructor
    · intro accepted
      exact ⟨r,hp,hinj,rreg,(encode_accepts q r cs hp hinj rreg).mp accepted⟩
    · rintro ⟨rows,hp,hinj,reg,yes⟩
      exact (encode_accepts q rows cs hp hinj reg).mpr yes
  · have nonmember : ¬ restrictedCover (cs,q) := by
      rintro ⟨r,hp,inj,reg,_⟩
      exact hv (shape.mpr ⟨(Shape.representation_iff cs q).mpr ⟨r,inj,hp⟩,
        (regular_iff_occurrences r cs hp).mpr reg⟩)
    simp [totalMatrix,hv,invalid_rejects,nonmember]

theorem clustering_solver_transfer (d : Instance → Bool) (hd : IsPolyTime d)
    (correct : ∀ z, d z = true ↔ accepts z) :
    ∃ f : List Column × ℕ → Bool, IsPolyTime f ∧ ∀ x, f x = true ↔ restrictedCover x :=
  ⟨fun x => d (totalMatrix x),isPolyTime_comp totalMatrix_time hd,
    fun x => (correct _).trans (totalMatrix_correct x)⟩

#print axioms totalMatrix_time
#print axioms totalMatrix_correct
#print axioms clustering_solver_transfer
end DenseClustering
