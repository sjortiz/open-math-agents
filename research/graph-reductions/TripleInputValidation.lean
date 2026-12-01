import TripleConflictCorrect

/-! Polynomial-time validation for arbitrary binary-labelled lists of triples. -/

namespace TripleConflictEncoding

open Computability Turing BitstringEncoding ComplexityTheory PolyTimeSqrtH4Proof

private theorem and_time {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x && g x) := by
  have result := isPolyTime_ite hf hg (isPolyTime_const false)
  convert result using 1
  funext x
  cases f x <;> simp

private theorem not_time {α : Type} [BitstringEncoding α] {f : α → Bool}
    (hf : IsPolyTime f) : IsPolyTime (fun x => !(f x)) := by
  have result := isPolyTime_ite hf (isPolyTime_const false) (isPolyTime_const true)
  convert result using 1
  funext x
  cases f x <;> simp

private theorem less_time {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => decide (f x < g x)) := by
  have rev := isPolyTime_comp (isPolyTime_pair hg hf) isPolyTime_leNat
  have r := not_time rev
  convert r using 1
  funext x
  by_cases h : f x < g x
  · simp [h,Nat.not_le_of_gt h]
  · simp [h,Nat.le_of_not_gt h]

private def allPass {α : Type} (test : α → Bool) (xs : List α) : Bool :=
  decide ((xs.filter test).length = xs.length)

private theorem allPass_iff {α : Type} (test : α → Bool) (xs : List α) :
    allPass test xs = true ↔ ∀ x ∈ xs, test x = true := by
  simp only [allPass,decide_eq_true_eq,List.length_filter_eq_length_iff]

private theorem allPass_time {α : Type} [BitstringEncoding α] {f : α → Bool} (hf : IsPolyTime f) :
    IsPolyTime (allPass f) := by
  have count := isPolyTime_comp (isPolyTime_filter hf) isPolyTime_listLength
  have t := isPolyTime_comp (isPolyTime_pair count isPolyTime_listLength) natural_eq_time
  exact t

def goodColumn (n : ℕ) (a : Column) : Prop :=
  a.1 < n ∧ (∀ i, field i a < n) ∧ Function.Injective (fun i => field i a)

private def validOne (p : ℕ × Column) : Bool :=
  decide (p.2.1 < p.1) && decide (field 0 p.2 < p.1) && decide (field 1 p.2 < p.1) &&
    decide (field 2 p.2 < p.1) && !decide (field 0 p.2 = field 1 p.2) &&
    !decide (field 0 p.2 = field 2 p.2) && !decide (field 1 p.2 = field 2 p.2)

private theorem validOne_iff (n : ℕ) (a : Column) : validOne (n,a) = true ↔ goodColumn n a := by
  simp only [validOne,Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,decide_eq_true_eq,goodColumn]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hid,h0⟩,h1⟩,h2⟩,h01⟩,h02⟩,h12⟩
    refine ⟨hid,?_,?_⟩
    · intro i
      fin_cases i <;> assumption
    · intro i j he
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact False.elim (h01 he)
        | exact False.elim (h01 he.symm)
        | exact False.elim (h02 he)
        | exact False.elim (h02 he.symm)
        | exact False.elim (h12 he)
        | exact False.elim (h12 he.symm)
  · rintro ⟨h,hr,hi⟩
    exact ⟨⟨⟨⟨⟨⟨h,hr 0⟩,hr 1⟩,hr 2⟩,fun e => (by decide : (0 : Fin 3) ≠ 1) (hi e)⟩,
      fun e => (by decide : (0 : Fin 3) ≠ 2) (hi e)⟩,fun e => (by decide : (1 : Fin 3) ≠ 2) (hi e)⟩

private theorem validOne_time : IsPolyTime validOne := by
  have v := isPolyTime_snd (α := ℕ) (β := Column)
  have n := isPolyTime_fst (α := ℕ) (β := Column)
  have idNum := isPolyTime_comp v (isPolyTime_fst (α := ℕ) (β := ℕ × ℕ × ℕ))
  have get (i : Fin 3) := isPolyTime_comp v (field_time i)
  have neq (i j : Fin 3) := not_time (isPolyTime_comp (isPolyTime_pair (get i) (get j)) natural_eq_time)
  have bounds := and_time (and_time (and_time (less_time idNum n) (less_time (get 0) n))
    (less_time (get 1) n)) (less_time (get 2) n)
  have t := and_time (and_time (and_time bounds (neq 0 1)) (neq 0 2)) (neq 1 2)
  exact t

private def once (p : ℕ × List ℕ) : Bool :=
  decide (((p.2.map (fun x => (p.1,x))).filter (fun z => decide (z.1 = z.2))).length = 1)

private theorem once_time : IsPolyTime once := by
  have pairs := isPolyTime_distribRight (α := ℕ) (β := ℕ)
  have filtered := isPolyTime_comp pairs (isPolyTime_filter natural_eq_time)
  have count := isPolyTime_comp filtered isPolyTime_listLength
  have t := isPolyTime_comp (isPolyTime_pair count (isPolyTime_const 1)) natural_eq_time
  exact t

private theorem once_iff (a : ℕ) (xs : List ℕ) : once (a,xs) = true ↔ xs.count a = 1 := by
  simp only [once,decide_eq_true_eq,← List.countP_eq_length_filter,List.countP_map,List.count_eq_countP]
  have eq : ((fun z : ℕ × ℕ => decide (z.1 = z.2)) ∘ (fun x : ℕ => (a,x))) =
      (fun x : ℕ => x == a) := by
    funext x
    by_cases h : x = a
    · subst x
      simp
    · simp [h,Ne.symm h]
  rw [eq]

private def uniqueIds (cs : List Column) : Bool :=
  let ids := cs.map Prod.fst
  allPass once (ids.map (fun i => (i,ids)))

private theorem uniqueIds_time : IsPolyTime uniqueIds := by
  have ids := isPolyTime_map (isPolyTime_fst (α := ℕ) (β := ℕ × ℕ × ℕ))
  have outer := isPolyTime_comp (isPolyTime_pair ids ids) (isPolyTime_distribRight (α := List ℕ) (β := ℕ))
  have swap := isPolyTime_pair (isPolyTime_snd (α := List ℕ) (β := ℕ)) isPolyTime_fst
  have full := isPolyTime_comp (isPolyTime_comp outer (isPolyTime_map swap)) (allPass_time once_time)
  unfold uniqueIds
  simpa only [List.map_map,Function.comp_def] using full

private theorem uniqueIds_iff (cs : List Column) : uniqueIds cs = true ↔ (cs.map Prod.fst).Nodup := by
  simp only [uniqueIds,allPass_iff,List.forall_mem_map,once_iff,List.nodup_iff_count_eq_one]

def valid (x : List Column × ℕ) : Bool :=
  let n := x.2 * 3
  decide (x.1.length = n) && uniqueIds x.1 && allPass validOne (x.1.map (fun a => (n,a)))

theorem valid_time : IsPolyTime valid := by
  have cs := isPolyTime_fst (α := List Column) (β := ℕ)
  have q := isPolyTime_snd (α := List Column) (β := ℕ)
  have n := isPolyTime_comp (isPolyTime_pair q (isPolyTime_const 3)) isPolyTime_mulNat
  have len := isPolyTime_comp cs isPolyTime_listLength
  have size := isPolyTime_comp (isPolyTime_pair len n) natural_eq_time
  have unique := isPolyTime_comp cs uniqueIds_time
  have rows := isPolyTime_comp (isPolyTime_pair n cs) (isPolyTime_distribRight (α := ℕ) (β := Column))
  have full := and_time (and_time size unique) (isPolyTime_comp rows (allPass_time validOne_time))
  exact full

theorem valid_iff (cs : List Column) (q : ℕ) :
    valid (cs,q) = true ↔ cs.length = q*3 ∧ (cs.map Prod.fst).Nodup ∧
      ∀ a ∈ cs, goodColumn (q*3) a := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,uniqueIds_iff,allPass_iff,
    List.forall_mem_map,validOne_iff,and_assoc]

#print axioms valid_time
#print axioms valid_iff
end TripleConflictEncoding
