import G52
import Splice

/-! The four matching masks found by the independent catalogue investigation,
checked on the original simple graph and with a multiplicity-one marked edge. -/

open SimpleGraph OMA.PetersenDisproof StarMatching
namespace G52Four

private def mate : Fin 4 → Fin 52 → Fin 52 := ![
![4,2,1,16,0,7,8,5,6,10,9,31,14,15,12,13,3,21,22,23,24,17,18,19,20,26,25,28,27,32,33,11,29,30,38,39,40,41,34,35,36,37,43,42,45,44,48,49,46,47,51,50],
![1,0,6,16,7,17,2,4,12,13,14,15,8,9,10,11,3,5,19,18,24,23,34,21,20,29,30,31,32,25,26,27,28,51,22,36,35,50,40,41,38,39,46,47,48,49,42,43,44,45,37,33],
![39,5,3,2,7,1,8,4,6,13,11,10,15,9,45,12,51,18,17,20,19,23,24,21,22,26,25,31,48,32,33,27,29,30,35,34,37,36,41,0,42,38,40,44,43,14,49,50,28,46,47,16],
![39,2,1,7,6,17,4,3,9,8,11,10,15,16,45,12,13,5,19,18,33,24,34,25,21,23,27,26,48,31,32,29,30,20,22,36,35,41,40,0,38,37,46,44,43,14,42,49,28,47,51,50]]

set_option maxRecDepth 20000 in
private theorem invol : ∀ i v, mate i (mate i v)=v := by decide +kernel

set_option maxRecDepth 20000 in
private theorem adjacent : ∀ i v, G52.Adj v (mate i v) := by decide +kernel

private def matching (i : Fin 4) : G52.Subgraph where
  verts := Set.univ
  Adj v w := mate i v=w
  adj_sub := by rintro v _ rfl; exact adjacent i v
  edge_vert _ := Set.mem_univ _
  symm := ⟨by rintro v _ rfl; exact invol i v⟩

private def times (v w : Fin 52) := (Finset.univ.filter (fun i => mate i v=w)).card

set_option maxRecDepth 20000 in
private theorem table : graphEdges.all (fun e => decide (0 < times e.1 e.2)) = true := by decide +kernel

private theorem times_comm (v w : Fin 52) : times v w=times w v := by
  unfold times
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor <;> rintro rfl <;> exact invol i _

theorem data :
    ∃ A : Fin 4 → G52.Subgraph, (∀ i, (A i).IsPerfectMatching) ∧
      (∀ e∈G52.edgeSet, 0 < StarMatching.multiplicity A e) ∧
      StarMatching.multiplicity A s(0,1)=1 := by
  classical
  have count (x y : Fin 52) : StarMatching.multiplicity matching s(x,y)=times x y := by
    rw [multiplicity_mk]
    unfold times
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  refine ⟨matching,fun i => Subgraph.isPerfectMatching_iff.mpr
    (fun v => ⟨mate i v,rfl,fun w h => (show mate i v=w from h).symm⟩),?_,?_⟩
  · intro e he
    induction e using Sym2.inductionOn with | _ x y =>
      rw [count]
      have pos {u v} (h : (u,v) ∈ graphEdges) : 0 < times u v :=
        of_decide_eq_true (List.all_eq_true.mp table (u,v) h)
      rcases (show (x,y)∈graphEdges ∨ (y,x)∈graphEdges from he) with h|h
      · exact pos h
      · exact times_comm x y ▸ pos h
  · rw [count]
    decide +kernel

end G52Four
#print axioms G52Four.data
