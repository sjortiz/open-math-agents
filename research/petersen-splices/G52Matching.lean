import G52
import StarMatching

/-! Six perfect matchings on the catalogue's 52-vertex obstruction to a Petersen coloring. -/

namespace G52Matching
open SimpleGraph BergeFulkersonConjecture OMA.PetersenDisproof

private def mate : Fin 6 → Fin 52 → Fin 52 := ![
![39,2,1,7,6,17,4,3,9,8,11,10,14,15,12,13,51,5,22,23,33,24,18,19,21,29,30,31,32,25,26,27,28,20,38,36,35,41,34,0,42,37,40,44,43,49,48,50,46,45,47,16],
![39,5,3,2,7,1,8,4,6,13,11,10,15,9,45,12,51,21,19,18,33,17,24,25,22,23,27,26,48,31,32,29,30,20,35,34,40,50,41,0,36,38,46,44,43,14,42,49,28,47,37,16],
![1,0,3,2,6,7,4,5,12,10,9,15,8,16,45,11,13,18,17,20,19,23,24,21,22,26,25,28,27,31,32,29,30,51,35,34,37,36,40,41,38,39,43,42,48,14,49,50,44,46,47,33],
![4,2,1,16,0,7,8,5,6,10,9,31,14,15,12,13,3,18,17,20,19,24,34,25,21,23,30,28,27,32,26,11,29,51,22,36,35,50,40,41,38,39,46,47,48,49,42,43,44,45,37,33],
![1,0,6,16,7,17,2,4,12,13,14,15,8,9,10,11,3,5,19,18,24,23,34,21,20,26,25,31,48,32,33,27,29,30,22,39,37,36,41,35,42,38,40,47,45,44,49,43,28,46,51,50],
![4,5,6,7,0,1,2,3,9,8,14,31,15,16,10,12,13,21,22,23,24,17,18,19,20,29,27,26,32,25,33,11,28,30,38,39,40,41,34,35,36,37,43,42,45,44,48,49,46,47,51,50]]

set_option maxRecDepth 20000 in
private theorem invol : ∀ i v, mate i (mate i v)=v := by decide +kernel

set_option maxRecDepth 20000 in
private theorem adjacent : ∀ i v, G52.Adj v (mate i v) := by decide +kernel

private def matching (i : Fin 6) : G52.Subgraph where
  verts := Set.univ
  Adj v w := mate i v=w
  adj_sub := by rintro v _ rfl; exact adjacent i v
  edge_vert _ := Set.mem_univ _
  symm := ⟨by rintro v _ rfl; exact invol i v⟩

private def times (v w : Fin 52) := (Finset.univ.filter (fun i => mate i v=w)).card

set_option maxRecDepth 20000 in
private theorem table : graphEdges.all (fun e => times e.1 e.2 == 2) = true := by decide +kernel

private theorem times_comm (v w : Fin 52) : times v w=times w v := by
  unfold times
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor <;> rintro rfl <;> exact (invol i _)

theorem six_cover : ∃ M : Fin 6 → G52.Subgraph, IsPerfectMatchingCover G52 6 2 M := by
  refine ⟨matching,?_,?_⟩
  · intro i
    apply Subgraph.isPerfectMatching_iff.mpr
    intro v
    exact ⟨mate i v,rfl,fun w h => (show mate i v=w from h).symm⟩
  · intro e
    induction e using Sym2.inductionOn with
    | _ v w =>
      intro adj
      have count {a b : Fin 52} (h : (a,b) ∈ graphEdges) : times a b=2 :=
        beq_iff_eq.mp (List.all_eq_true.mp table (a,b) h)
      have eq : times v w=2 := by
        rcases (show (v,w) ∈ graphEdges ∨ (w,v) ∈ graphEdges from adj) with h|h
        · exact count h
        · exact (times_comm v w).trans (count h)
      classical
      convert eq using 1
      unfold times
      congr 1
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact Subgraph.mem_edgeSet

theorem no_petersen : ¬ ∃ φ, PetersenColoringConjecture.IsPetersenColoring G52 φ := by
  rintro ⟨φ,hφ⟩
  let red (k : Fin 3) : CP := (paint φ (up k 0) (up (k + 2) 5), paint φ (lo k 6) (lo (k + 2) 3))
  have cf (k : Fin 3) : ⟨red k, red (k + 1), paint φ (junc k) 51⟩ ∈ fRows := by
    have ht := col_w hφ (up_n k); have hb := col_w hφ (lo_n k); have hg := v_star hφ (ju_n k)
    rw [paint_comm φ (lo k 0) (up k 6)] at hb
    rw [paint_comm φ (junc k) (up k 3), paint_comm φ (junc k) (lo k 5)] at hg
    simpa only [red, (by decide : ∀ k : Fin 3, k + 1 + 2 = k),
      paint_comm φ (up k 5) (up (k + 1) 0), paint_comm φ (lo k 3) (lo (k + 1) 6)] using f_mem ht hb hg
  exact no_ring (cf 0) (cf 1) (cf 2)

end G52Matching
#print axioms G52Matching.six_cover
#print axioms G52Matching.no_petersen
