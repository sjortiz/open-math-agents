import UpstreamPolyTime
import IncidenceCoverGap
import Mathlib.Data.List.OfFn

/-! Polynomial-time dense binary coordinates for the balanced triple clustering construction. -/

namespace DenseClustering

open Computability Turing BitstringEncoding ComplexityTheory PolyTimeSqrtH4Proof
open IncidenceCoverGraph

abbrev Column := ℕ × (ℕ × (ℕ × ℕ))
abbrev Label := ℕ × ℕ
abbrev Coordinate := Label × Label

def field (i : Fin 3) (c : Column) : ℕ := ![c.2.1,c.2.2.1,c.2.2.2] i
def point (tag : ℕ) (a : ℕ) : Label := (tag,a)
def slot (i : Fin 3) (c : Column) : Label := point i.val c.1
def twin (b : Bool) (a : ℕ) : Label := point (if b then 4 else 3) a

def coordinate (kind : Fin 3) (i : Fin 3) (c : Column) : Coordinate :=
  (slot i c, ![slot (i+1) c,twin false (field i c),twin true (field i c)] kind)

def rowEdge (c : Column) : Coordinate := (twin false c.1,twin true c.1)
def three {α : Type} (f : Fin 3 → α) : List α := [f 0,f 1,f 2]
def points (cs : List Column) : List Label :=
  cs.flatMap (fun c => three (fun i => slot i c)) ++
    (cs.map (fun c => twin false c.1) ++ cs.map (fun c => twin true c.1))
def edgeBlock (kind : Fin 3) (cs : List Column) : List Coordinate :=
  cs.flatMap fun c => three (fun i => coordinate kind i c)
def edges (cs : List Column) : List Coordinate :=
  edgeBlock 0 cs ++ (edgeBlock 1 cs ++ (edgeBlock 2 cs ++ cs.map rowEdge))
def bit (p : Coordinate × Label) : Bool := decide (p.2 = p.1.1 ∨ p.2 = p.1.2)
def matrix (cs : List Column) : List (List Bool) :=
  (edges cs).map fun e => (points cs).map fun v => bit (e,v)

private theorem field_time (i : Fin 3) : IsPolyTime (field i) := by
  have tail := isPolyTime_comp (isPolyTime_snd (α := ℕ) (β := ℕ × (ℕ × ℕ)))
    (isPolyTime_snd (α := ℕ) (β := ℕ × ℕ))
  fin_cases i
  · change IsPolyTime (fun c : Column => c.2.1)
    exact isPolyTime_comp isPolyTime_snd isPolyTime_fst
  · change IsPolyTime (fun c : Column => c.2.2.1)
    exact isPolyTime_comp tail isPolyTime_fst
  · change IsPolyTime (fun c : Column => c.2.2.2)
    exact isPolyTime_comp tail isPolyTime_snd

private theorem slot_time (i : Fin 3) : IsPolyTime (slot i) :=
  isPolyTime_pair (isPolyTime_const _) isPolyTime_fst

private theorem twin_time {α : Type} [BitstringEncoding α] {f : α → ℕ}
    (b : Bool) (h : IsPolyTime f) : IsPolyTime (fun x => twin b (f x)) :=
  isPolyTime_pair (isPolyTime_const _) h

private theorem coordinate_time (kind i : Fin 3) : IsPolyTime (coordinate kind i) := by
  fin_cases kind
  · exact isPolyTime_pair (slot_time i) (slot_time (i+1))
  · exact isPolyTime_pair (slot_time i) (twin_time false (field_time i))
  · exact isPolyTime_pair (slot_time i) (twin_time true (field_time i))

private theorem append_time {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f g : α → List β} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x ++ g x) :=
  isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_append

private theorem three_time {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : Fin 3 → α → β} (h : ∀ i, IsPolyTime (f i)) :
    IsPolyTime (fun x => three (fun i => f i x)) :=
  append_time (isPolyTime_comp (h 0) isPolyTime_singleton)
    (append_time (isPolyTime_comp (h 1) isPolyTime_singleton) (isPolyTime_comp (h 2) isPolyTime_singleton))

private theorem points_time : IsPolyTime points :=
  append_time (isPolyTime_flatMap (three_time slot_time))
    (append_time (isPolyTime_map (twin_time false isPolyTime_fst)) (isPolyTime_map (twin_time true isPolyTime_fst)))

private theorem edges_time : IsPolyTime edges := by
  have block (k : Fin 3) : IsPolyTime (edgeBlock k) :=
    isPolyTime_flatMap (three_time (coordinate_time k))
  have rest : IsPolyTime rowEdge := isPolyTime_pair (twin_time false isPolyTime_fst) (twin_time true isPolyTime_fst)
  exact append_time (block 0) (append_time (block 1) (append_time (block 2) (isPolyTime_map rest)))

private theorem natEq_time : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have rev := isPolyTime_comp (isPolyTime_pair (isPolyTime_snd (α := ℕ) (β := ℕ)) isPolyTime_fst)
    isPolyTime_leNat
  have h := isPolyTime_ite isPolyTime_leNat rev (isPolyTime_const false)
  convert h using 1
  funext p
  by_cases h : p.1 ≤ p.2 <;> simp [h] <;> omega

private theorem labelEq_time {α : Type} [BitstringEncoding α] {f g : α → Label}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => decide (f x = g x)) := by
  have first := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp hf isPolyTime_fst)
    (isPolyTime_comp hg isPolyTime_fst)) natEq_time
  have second := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp hf isPolyTime_snd)
    (isPolyTime_comp hg isPolyTime_snd)) natEq_time
  have h := isPolyTime_ite first second (isPolyTime_const false)
  convert h using 1
  funext x
  by_cases eq : (f x).1 = (g x).1 <;> simp [eq,Prod.ext_iff]

private theorem bit_time : IsPolyTime bit := by
  have e := isPolyTime_fst (α := Coordinate) (β := Label)
  have a := isPolyTime_snd (α := Coordinate) (β := Label)
  have left := labelEq_time a (isPolyTime_comp e isPolyTime_fst)
  have right := labelEq_time a (isPolyTime_comp e isPolyTime_snd)
  have h := isPolyTime_ite left (isPolyTime_const true) right
  convert h using 1
  funext p
  by_cases eq : p.2 = p.1.1 <;> simp [bit,eq]

theorem matrix_time : IsPolyTime matrix := by
  have row := isPolyTime_comp (isPolyTime_distribRight (α := Coordinate) (β := Label))
    (isPolyTime_map bit_time)
  have pair := isPolyTime_comp (isPolyTime_pair points_time edges_time)
    (isPolyTime_distribRight (α := List Label) (β := Coordinate))
  have swap := isPolyTime_pair (isPolyTime_snd (α := List Label) (β := Coordinate)) isPolyTime_fst
  have all := isPolyTime_comp pair (isPolyTime_map (isPolyTime_comp swap row))
  unfold matrix
  simpa only [List.map_map,Function.comp_def] using all

#print axioms matrix_time
end DenseClustering
