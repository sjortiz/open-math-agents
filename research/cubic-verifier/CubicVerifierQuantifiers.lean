import PNPResearch.PolyTimePrimitives
import Mathlib.Data.Finset.Card

/-! Polynomial-time bounded quantification over a uniformly generated range. -/

namespace CubicVerifierQuantifiers

open Computability ComplexityTheory PolyTimeSqrtH4Proof

private theorem filter_range_time {α : Type} [BitstringEncoding α]
    (n : α → ℕ) (p : α × ℕ → Bool)
    (hr : IsPolyTime (fun x => List.range (n x))) (hp : IsPolyTime p) :
    IsPolyTime (fun x => ((List.range (n x)).filter (fun i => p (x, i))).length) := by
  have hPairs : IsPolyTime (fun x => (List.range (n x)).map (fun i => (x, i))) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_id hr) isPolyTime_distribRight
  have hCount := isPolyTime_comp (isPolyTime_comp hPairs (isPolyTime_filter hp))
    (isPolyTime_listLength (α := α × ℕ))
  simpa only [List.filter_map, List.length_map, Function.comp_def] using hCount

/-- If the range can be produced in polynomial time, test all its entries in polynomial time. -/
theorem forall_time {α : Type} [BitstringEncoding α]
    (n : α → ℕ) (p : α × ℕ → Bool)
    (hr : IsPolyTime (fun x => List.range (n x))) (hp : IsPolyTime p) :
    IsPolyTime (fun x => decide (∀ i : Fin (n x), p (x, i.val) = true)) := by
  have hNotEq : (fun a => if p a then false else true) = (fun a => !p a) := by
    funext a
    cases p a <;> rfl
  have hNot : IsPolyTime (fun a => !p a) :=
    hNotEq ▸ isPolyTime_ite hp (isPolyTime_const false) (isPolyTime_const true)
  have htime := isPolyTime_comp
    (isPolyTime_pair (filter_range_time n (fun a => !p a) hr hNot)
      (isPolyTime_const (0 : ℕ))) isPolyTime_leNat
  have hEq : (fun x => decide (((List.range (n x)).filter (fun i => !p (x, i))).length ≤ 0))
      = (fun x => decide (∀ i : Fin (n x), p (x, i.val) = true)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    have hBool (a : Bool) : (¬ (!a) = true) ↔ a = true := by cases a <;> decide
    simp only [decide_eq_true_eq, Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff,
      List.mem_range, hBool]
    exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩
  exact hEq ▸ htime

/-- Count the indices satisfying the predicate, using the same generated range. -/
theorem count_time {α : Type} [BitstringEncoding α]
    (n : α → ℕ) (p : α × ℕ → Bool)
    (hr : IsPolyTime (fun x => List.range (n x))) (hp : IsPolyTime p) :
    IsPolyTime (fun x => (Finset.univ.filter (fun i : Fin (n x) =>
      p (x, i.val) = true)).card) := by
  have hEq : (fun x => ((List.range (n x)).filter (fun i => p (x, i))).length)
      = (fun x => (Finset.univ.filter (fun i : Fin (n x) => p (x, i.val) = true)).card) := by
    funext x
    let emb : Fin (n x) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    let suitable := (List.range (n x)).filter (fun i => p (x, i))
    have hMap : (Finset.univ.filter
        (fun i : Fin (n x) => p (x, i.val) = true)).map emb = suitable.toFinset := by
      ext i
      constructor
      · intro hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        exact List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨List.mem_range.mpr j.isLt, (Finset.mem_filter.mp hj).2⟩)
      · intro hi
        obtain ⟨hlt, hp'⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
        exact Finset.mem_map.mpr ⟨⟨i, List.mem_range.mp hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'⟩, rfl⟩
    rw [← Finset.card_map emb, hMap, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  exact hEq ▸ filter_range_time n p hr hp

#print axioms forall_time
#print axioms count_time

end CubicVerifierQuantifiers
