import DenseClusteringOrder
import Mathlib.Data.List.Nodup

/-! A polynomial-time checker for the three-occurrence condition in dense clustering. -/

namespace DenseClustering

open Computability Turing BitstringEncoding ComplexityTheory PolyTimeSqrtH4Proof

/-- The slot IDs in the input order, retaining all occurrences. -/
def slotRows (cs : List Column) : List ℕ :=
  cs.flatMap fun c => three (fun i => field i c)

private theorem slotRows_time : IsPolyTime slotRows :=
  isPolyTime_flatMap (three_time field_time)

private def occursThree (p : List ℕ × ℕ) : Bool :=
  decide (((p.1.map (fun x => (p.2, x))).filter (fun z => decide (z.1 = z.2))).length = 3)

private theorem occursThree_time : IsPolyTime occursThree := by
  have swap : IsPolyTime (fun p : List ℕ × ℕ => (p.2, p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  have pairs := isPolyTime_comp swap (isPolyTime_distribRight (α := ℕ) (β := ℕ))
  have filtered := isPolyTime_comp pairs (isPolyTime_filter natEq_time)
  have count := isPolyTime_comp filtered isPolyTime_listLength
  have result := isPolyTime_comp (isPolyTime_pair count (isPolyTime_const 3)) natEq_time
  exact result

private theorem occursThree_iff (xs : List ℕ) (a : ℕ) :
    occursThree (xs, a) = true ↔ xs.count a = 3 := by
  simp only [occursThree, decide_eq_true_eq, ← List.countP_eq_length_filter,
    List.countP_map, List.count_eq_countP]
  have heq : ((fun z : ℕ × ℕ => decide (z.1 = z.2)) ∘ (fun x : ℕ => (a, x))) =
      (fun x : ℕ => x == a) := by
    funext x
    by_cases h : x = a
    · subst x
      simp
    · simp [h, Ne.symm h]
  rw [heq]

private def allPass {α : Type} (test : α → Bool) (xs : List α) : Bool :=
  decide ((xs.filter test).length = xs.length)

private theorem allPass_time {α : Type} [BitstringEncoding α] {test : α → Bool}
    (ht : IsPolyTime test) : IsPolyTime (allPass test) := by
  have count := isPolyTime_comp (isPolyTime_filter ht) isPolyTime_listLength
  have result := isPolyTime_comp (isPolyTime_pair count isPolyTime_listLength) natEq_time
  exact result

/-- Every ID represented in the column list must occur exactly three times
in the list of slot IDs. The structural checker separately controls which IDs exist. -/
def regular (cs : List Column) : Bool :=
  allPass occursThree ((cs.map Prod.fst).map fun a => (slotRows cs, a))

theorem regular_time : IsPolyTime regular := by
  have ids := isPolyTime_map (isPolyTime_fst (α := ℕ) (β := ℕ × ℕ × ℕ))
  have pairs := isPolyTime_comp (isPolyTime_pair slotRows_time ids)
    (isPolyTime_distribRight (α := List ℕ) (β := ℕ))
  have result := isPolyTime_comp pairs (allPass_time occursThree_time)
  exact result

theorem regular_iff (cs : List Column) :
    regular cs = true ↔ ∀ c ∈ cs, (slotRows cs).count c.1 = 3 := by
  simp only [regular, allPass, decide_eq_true_eq, List.length_filter_eq_length_iff,
    List.forall_mem_map, occursThree_iff]

/-- Multiplicity and the set of tested IDs are independent of input column order. -/
theorem regular_perm {cs ds : List Column} (h : cs.Perm ds) : regular cs = regular ds := by
  apply Bool.eq_iff_iff.mpr
  rw [regular_iff, regular_iff]
  have hrows : (slotRows cs).Perm (slotRows ds) :=
    h.flatMap (fun _ _ => List.Perm.refl _)
  simp only [h.mem_iff, hrows.count_eq]

private theorem product_map {α β γ : Type} (as : List α) (bs : List β) (f : α × β → γ) :
    (as ×ˢ bs).map f = as.flatMap fun a => bs.map (fun b => f (a, b)) := by
  induction as with
  | nil => simp
  | cons a as ih => simp [List.product_cons, List.map_map, ih, Function.comp_def]

private theorem field_packed {n : ℕ} (rows : Fin n → Fin 3 → Fin n) (a : Fin n) (i : Fin 3) :
    field i (packed rows a) = (rows a i).val := by
  fin_cases i <;> rfl

private theorem slotRows_columns {n : ℕ} (rows : Fin n → Fin 3 → Fin n) :
    slotRows (columns rows) =
      (List.finRange n ×ˢ List.finRange 3).map (fun z => (rows z.1 z.2).val) := by
  rw [product_map]
  simp only [slotRows, columns, List.ofFn_eq_map, List.flatMap_map,
    field_packed, three, show List.finRange 3 = [0, 1, 2] by decide, List.map_cons, List.map_nil]

theorem count_slotRows_columns {n : ℕ} (rows : Fin n → Fin 3 → Fin n) (b : Fin n) :
    (slotRows (columns rows)).count b.val = (IncidenceCoverGraph.occurrences rows b).card := by
  classical
  let ps := List.finRange n ×ˢ List.finRange 3
  have nd : ps.Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
  have enum : ps.toFinset = Finset.univ := by
    ext ⟨a,i⟩
    simp [ps]
  have hp := nd.card_eq_countP (P := fun p : Fin n × Fin 3 => rows p.1 p.2 = b)
  rw [enum] at hp
  rw [slotRows_columns, List.count_eq_countP, List.countP_map, IncidenceCoverGraph.occurrences, hp]
  apply List.countP_congr
  intro p _
  simp [Fin.ext_iff]

/-- On any representation of the indexed columns, the test accepts exactly
when every indexed row has three occurrences. -/
theorem regular_iff_occurrences {n : ℕ} (rows : Fin n → Fin 3 → Fin n)
    (cs : List Column) (h : cs.Perm (columns rows)) :
    regular cs = true ↔ ∀ b, (IncidenceCoverGraph.occurrences rows b).card = 3 := by
  rw [regular_perm h, regular_iff]
  constructor
  · intro good b
    rw [← count_slotRows_columns rows b]
    exact good (packed rows b) (List.mem_ofFn.mpr ⟨b, rfl⟩)
  · intro good c hc
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hc
    change (slotRows (columns rows)).count b.val = 3
    rw [count_slotRows_columns]
    exact good b

end DenseClustering
