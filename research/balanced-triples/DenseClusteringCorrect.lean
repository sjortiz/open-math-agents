import DenseClustering

/-! The machine emits each bit of the specified Euclidean input in its original ordering. -/

namespace DenseClustering

open IncidenceCoverGraph

def code {n : ℕ} : Points n n → Label
  | .slot a i => point i.val a.val
  | .left b => twin false b.val
  | .right b => twin true b.val

private theorem code_injective {n : ℕ} : Function.Injective (code (n := n)) := by
  intro a b h
  cases a <;> cases b <;> simp [code,point,twin,Prod.ext_iff,Fin.ext_iff] at * <;> omega

variable {n : ℕ} (rows : Fin n → Fin 3 → Fin n)

def packed (a : Fin n) : Column := (a.val,(rows a 0).val,(rows a 1).val,(rows a 2).val)
def columns : List Column := List.ofFn (packed rows)

private theorem ofSum {m n : ℕ} {α : Type} (f : Fin m ⊕ Fin n → α) :
    List.ofFn (fun i => f (finSumFinEquiv.symm i)) =
      List.ofFn (fun i => f (.inl i)) ++ List.ofFn (fun i => f (.inr i)) := by
  rw [List.ofFn_add]
  have left (i : Fin m) : finSumFinEquiv.symm (Fin.castLE (Nat.le_add_right m n) i) = Sum.inl i :=
    finSumFinEquiv_symm_apply_castAdd i
  simp [left]

private theorem ofProd {m : ℕ} {α : Type} (f : Fin m × Fin 3 → α) :
    List.ofFn (fun x => f (finProdFinEquiv.symm x)) =
      (List.ofFn (fun c : Fin m => three (fun i => f (c,i)))).flatten := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext c
  have h (j : Fin 3) (lt : c.val*3+j.val < m*3) :
      finProdFinEquiv.symm (⟨c.val*3+j.val,lt⟩ : Fin (m*3)) = (c,j) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change c.val*3+j.val = j.val+3*c.val
    omega
  simp only [h]
  simp [three,List.ofFn_succ]

private theorem ofCast {m n : ℕ} {α : Type} (h : m = n) (f : Fin n → α) :
    List.ofFn (fun i => f (finCongr h i)) = List.ofFn f := by
  subst n
  rfl

private def rawPoint {n : ℕ} : (Fin n × Fin 3) ⊕ (Fin n ⊕ Fin n) → Points n n
  | .inl (a,i) => .slot a i
  | .inr (.inl a) => .left a
  | .inr (.inr a) => .right a

private def pointIndex {n : ℕ} (i : Fin (n*3+(n+n))) : Points n n :=
  rawPoint ((Equiv.sumCongr finProdFinEquiv.symm finSumFinEquiv.symm) (finSumFinEquiv.symm i))

private theorem allPoints {k : ℕ} (balance : n*3+(n+n) = k*3) :
    points (columns rows) = List.ofFn (fun v => code (finLabels balance v)) := by
  have h (i : Fin (k*3)) : finLabels balance i = pointIndex (finCongr balance.symm i) := by
    unfold finLabels pointIndex
    simp only [Equiv.trans_apply,Equiv.coe_fn_mk]
    generalize (Equiv.sumCongr finProdFinEquiv.symm finSumFinEquiv.symm) _ = u
    rcases u with ⟨a,j⟩ | (a|a) <;> rfl
  simp only [h]
  rw [ofCast balance.symm (fun i => code (pointIndex i))]
  unfold pointIndex
  rw [ofSum (fun x => code (rawPoint ((Equiv.sumCongr finProdFinEquiv.symm finSumFinEquiv.symm) x)))]
  simp only [Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr]
  rw [ofProd (fun x => code (rawPoint (.inl x))),
    ofSum (fun x => code (rawPoint (.inr x)))]
  simp [points,columns,List.flatMap_def,Function.comp_def,packed,rawPoint,code,slot]

private def edgeCode {n : ℕ} (x : Points n n × Points n n) : Coordinate := (code x.1,code x.2)

private theorem allEdges : edges (columns rows) =
    List.ofFn (fun j => edgeCode (endpoints rows (edgeNames j))) := by
  have left {m l : ℕ} (i : Fin m) : finSumFinEquiv.symm (Fin.castLE (Nat.le_add_right m l) i) = Sum.inl i :=
    finSumFinEquiv_symm_apply_castAdd i
  simp only [edgeNames,Equiv.trans_apply,
    List.ofFn_add (n := n*3) (m := n*3+(n*3+n)), List.ofFn_add (n := n*3) (m := n*3+n),
    List.ofFn_add (n := n*3) (m := n),left,finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,Equiv.refl_apply]
  rw [ofProd (fun x => edgeCode (endpoints rows (.inl x))),
    ofProd (fun x => edgeCode (endpoints rows (.inr (.inl x)))),
    ofProd (fun x => edgeCode (endpoints rows (.inr (.inr (.inl x)))))]
  simp [edges,edgeBlock,columns,List.flatMap_def,Function.comp_def,coordinate,rowEdge,
    three,endpoints,edgeCode,slot,code,field,packed]

/-- A direct equality of nested lists, including the order of all coordinates and points. -/
theorem matrix_eq_explicit {k : ℕ} (balance : n*3+(n+n) = k*3) :
    matrix (columns rows) = List.ofFn (fun j => List.ofFn (fun v => explicitBits rows balance j v)) := by
  rw [matrix,allEdges,allPoints rows balance]
  simp only [List.map_ofFn,Function.comp_def]
  apply congrArg List.ofFn
  funext j
  apply congrArg List.ofFn
  funext v
  simp [bit,edgeCode,explicitBits,code_injective.eq_iff]

#print axioms matrix_eq_explicit

def readBits {d v : ℕ} (m : List (List Bool)) (i : Fin d) (j : Fin v) : Bool :=
  (m.getD i.val []).getD j.val false

theorem read_matrix {k : ℕ} (balance : n*3+(n+n) = k*3) :
    readBits (matrix (columns rows)) = explicitBits rows balance := by
  rw [matrix_eq_explicit rows balance]
  funext i j
  simp [readBits,List.getD_eq_getElem?_getD,i.isLt,j.isLt]

open BalancedMeans BinaryTripleObjective

/-- The polynomial-time emitted list of coordinate rows has the exact balanced-clustering gap. -/
theorem exactCover_iff_compiled_cut (q : ℕ) (rows : Fin (q*3) → Fin 3 → Fin (q*3))
    (inj : ∀ c, Function.Injective (rows c)) (reg : ∀ b, (occurrences rows b).card = 3) :
    ExactCover rows ↔ ∃ p : Layout (q*5) 3, euclideanEnergy (realPoints
      (readBits (d := q*3*3 + (q*3*3 + (q*3*3 + q*3))) (matrix (columns rows)))) p <
        30*(q:ℝ)+4/3 := by
  have balance : q*3*3+(q*3+q*3) = q*5*3 := by omega
  rw [read_matrix rows balance]
  have h := exactCover_iff_below_gap rows balance inj reg
  convert h using 1
  push_cast
  ring_nf

#print axioms exactCover_iff_compiled_cut
end DenseClustering
