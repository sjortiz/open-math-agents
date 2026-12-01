import CliqueCoverEncoding
import CliqueCoverTriples
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.ProdSigma

/-! Compile a list of labelled triples into a conflict graph in polynomial time. -/

namespace TripleConflictEncoding

open Computability Turing BitstringEncoding ComplexityTheory PolyTimeSqrtH4Proof
open CliqueCoverEncoding

/-- A column identifier followed by its three row labels. -/
abbrev Column := ℕ × (ℕ × (ℕ × ℕ))

def field (i : Fin 3) (c : Column) : ℕ := ![c.2.1,c.2.2.1,c.2.2.2] i

theorem field_time (i : Fin 3) : IsPolyTime (field i) := by
  have tail := isPolyTime_comp (isPolyTime_snd (α := ℕ) (β := ℕ × (ℕ × ℕ)))
    (isPolyTime_snd (α := ℕ) (β := ℕ × ℕ))
  fin_cases i
  · change IsPolyTime (fun c : Column => c.2.1)
    exact isPolyTime_comp isPolyTime_snd isPolyTime_fst
  · change IsPolyTime (fun c : Column => c.2.2.1)
    exact isPolyTime_comp tail isPolyTime_fst
  · change IsPolyTime (fun c : Column => c.2.2.2)
    exact isPolyTime_comp tail isPolyTime_snd

private theorem natural_eq_time : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have swap := isPolyTime_comp (isPolyTime_pair (isPolyTime_snd (α := ℕ) (β := ℕ)) isPolyTime_fst)
    isPolyTime_leNat
  have time := isPolyTime_ite isPolyTime_leNat swap (isPolyTime_const false)
  convert time using 1
  funext p
  by_cases h : p.1 ≤ p.2 <;> simp [h] <;> omega

private theorem any_time {α : Type} [BitstringEncoding α] (fs : List (α → Bool))
    (hf : ∀ f ∈ fs, IsPolyTime f) : IsPolyTime (fun x => fs.any fun f => f x) := by
  induction fs with
  | nil => exact isPolyTime_const false
  | cons f fs ih =>
    have head := hf f List.mem_cons_self
    have tail := ih (fun g hg => hf g (List.mem_cons_of_mem _ hg))
    have t := isPolyTime_ite head (isPolyTime_const true) tail
    convert t using 1
    funext x
    cases e : f x <;> simp [e]

private def matchAt (ij : Fin 3 × Fin 3) (p : Column × Column) : Bool :=
  decide (field ij.1 p.1 = field ij.2 p.2)

private def overlaps (p : Column × Column) : Bool :=
  ((List.finRange 3).product (List.finRange 3)).any (fun ij => matchAt ij p)

theorem overlaps_iff (p : Column × Column) :
    overlaps p = true ↔ ∃ i j, field i p.1 = field j p.2 := by
  simp [overlaps,matchAt,List.mem_finRange]

private theorem overlaps_time : IsPolyTime overlaps := by
  let indices := (List.finRange 3).product (List.finRange 3)
  have t := any_time (indices.map matchAt) (by
    intro f hf
    obtain ⟨ij,_,rfl⟩ := List.mem_map.mp hf
    have left := isPolyTime_comp (isPolyTime_fst (α := Column) (β := Column)) (field_time ij.1)
    have right := isPolyTime_comp (isPolyTime_snd (α := Column) (β := Column)) (field_time ij.2)
    have both := isPolyTime_comp (isPolyTime_pair left right) natural_eq_time
    exact both)
  unfold overlaps
  simpa only [indices, List.any_map, Function.comp_def] using t

def keep (p : Column × Column) : Bool :=
  if p.2.1 ≤ p.1.1 then false else overlaps p

theorem keep_iff (p : Column × Column) :
    keep p = true ↔ p.1.1 < p.2.1 ∧ ∃ i j, field i p.1 = field j p.2 := by
  by_cases h : p.2.1 ≤ p.1.1
  · simp [keep,h,Nat.not_lt_of_ge h]
  · simp [keep,h,Nat.lt_of_not_ge h,overlaps_iff]

private theorem keep_time : IsPolyTime keep := by
  have reverseLe : IsPolyTime (fun p : Column × Column => decide (p.2.1 ≤ p.1.1)) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst)) isPolyTime_leNat
  unfold keep
  simpa only [decide_eq_true_eq] using
    isPolyTime_ite reverseLe (isPolyTime_const false) overlaps_time

private theorem cartesian_time {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (fun p : List α × List β => p.1.product p.2) := by
  have outer := isPolyTime_comp
    (isPolyTime_pair (isPolyTime_snd (α := List α) (β := List β)) isPolyTime_fst)
    (isPolyTime_distribRight (α := List β) (β := α))
  have inner := isPolyTime_comp
    (isPolyTime_pair (isPolyTime_snd (α := List β) (β := α)) isPolyTime_fst)
    (isPolyTime_distribRight (α := α) (β := β))
  have full := isPolyTime_comp outer (isPolyTime_flatMap inner)
  simpa only [List.product,List.flatMap_map] using full

def conflicts (cs : List Column) : List Edge :=
  ((cs.product cs).filter keep).map (fun p => (p.1.1,p.2.1))

theorem conflicts_time : IsPolyTime conflicts := by
  have prod := isPolyTime_comp (isPolyTime_pair (isPolyTime_id (α := List Column)) isPolyTime_id)
    (cartesian_time (α := Column) (β := Column))
  have filt := isPolyTime_comp prod (isPolyTime_filter keep_time)
  have left := isPolyTime_comp (isPolyTime_fst (α := Column) (β := Column))
    (isPolyTime_fst (α := ℕ) (β := ℕ × ℕ × ℕ))
  have right := isPolyTime_comp (isPolyTime_snd (α := Column) (β := Column))
    (isPolyTime_fst (α := ℕ) (β := ℕ × ℕ × ℕ))
  have t := isPolyTime_comp filt (isPolyTime_map (isPolyTime_pair left right))
  exact t

/-- For 3q columns on 3q rows the complement of an exact cover has 2q columns. -/
def compile (input : List Column × ℕ) : List OutputEdge × ℕ :=
  encode (conflicts input.1,input.2 + input.2)

theorem compile_time : IsPolyTime compile := by
  have es := isPolyTime_comp (isPolyTime_fst (α := List Column) (β := ℕ)) conflicts_time
  have q := isPolyTime_snd (α := List Column) (β := ℕ)
  have budget := isPolyTime_comp (isPolyTime_pair q q) isPolyTime_addNat
  have t := isPolyTime_comp (isPolyTime_pair es budget) encode_time
  exact t

theorem mem_conflicts (cs : List Column) (u v : ℕ) :
    (u,v) ∈ conflicts cs ↔ ∃ a ∈ cs, ∃ b ∈ cs, a.1 = u ∧ b.1 = v ∧
      u < v ∧ ∃ i j, field i a = field j b := by
  simp only [conflicts,List.mem_map,List.mem_filter,Prod.exists,keep_iff,Prod.mk.injEq]
  aesop

#print axioms compile_time
#print axioms mem_conflicts

end TripleConflictEncoding
