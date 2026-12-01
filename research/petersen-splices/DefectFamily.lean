import DefectSplice

/-! One exceptional row on Petersen and its infinite splice family. -/
namespace PetersenDefect

open SimpleGraph BergeFulkersonConjecture

private def mask (v : PetersenVertex) : Nat :=
  v.val.sum fun i => 2 ^ i.val

private def edges : Fin 4 → List (Nat × Nat)
  | 0 => [(3, 12), (3, 20), (3, 24), (5, 10), (6, 17), (9, 18)]
  | 1 => [(3, 12), (5, 18), (6, 24), (9, 20), (10, 17)]
  | 2 => [(3, 24), (5, 18), (6, 9), (10, 20), (12, 17)]
  | _ => [(3, 20), (5, 24), (6, 9), (10, 17), (12, 18)]

private def inTable (i : Fin 4) (v w : PetersenVertex) : Bool :=
  (edges i).contains (min (mask v) (mask w), max (mask v) (mask w))

private def matching (i : Fin 4) : petersenGraph.Subgraph where
  verts := Set.univ
  Adj v w := inTable i v w = true
  adj_sub := by
    have h : ∀ j v w, inTable j v w = true → petersenGraph.Adj v w := by decide +kernel
    intro v w
    exact h i v w
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => by simpa only [inTable, min_comm, max_comm] using h⟩

open OneTriangle StarMatching

def c : PetersenVertex := ⟨{1,2}, by decide⟩
def d : PetersenVertex := ⟨{3,4}, by decide⟩
def z : PetersenVertex := ⟨{0,1}, by decide⟩

theorem marked_certificate :
    ∃ B : Fin 4 → petersenGraph.Subgraph, OneDefect petersenGraph z B ∧ multiplicity B s(c,d)=1 := by
  have counts (x y : PetersenVertex) : multiplicity matching s(x,y) =
      (Finset.univ.filter (fun i => inTable i x y = true)).card := by
    rw [multiplicity_mk]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  refine ⟨matching, ⟨fun _ => rfl, ?_, ?_, ?_⟩, ?_⟩
  · have ok : ∀ (i : Fin 4) x, i ≠ 0 ∨ x ≠ z →
        ∃ y, inTable i x y=true ∧ ∀ u, inTable i x u=true → u=y := by decide +kernel
    exact ok
  · have ok : ∀ y, petersenGraph.Adj z y → inTable 0 z y=true := by decide +kernel
    exact ok
  · intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [counts]
      have ok : ∀ a b, petersenGraph.Adj a b →
          (Finset.univ.filter (fun i => inTable i a b = true)).card ∈ ([1,2] : List ℕ) := by decide +kernel
      simpa using ok x y he
  · rw [counts]
    decide +kernel

theorem residual_family_one_defect (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (a b : V), Fintype.card V=52+4*n ∧ G.Connected ∧ IsCubic G ∧ G.IsBridgeless ∧
      (¬ ∃ φ, StarMap G petersenGraph φ) ∧ G.Adj a b ∧
      Fintype.card (V ⊕ PetersenVertex)=62+4*n ∧
      ∃ F : Fin 4 → (splice G petersenGraph a b c d).Subgraph, OneDefect _ (.inr z) F := by
  classical
  obtain ⟨V,_,_,G,_,card,conn,hc,hb,no,_,A,pm,cover,a,b,ab,mark⟩ :=
    G52Matching.residual_family_four_six n
  obtain ⟨B,defect,bmark⟩ := marked_certificate
  refine ⟨V,_,_,G,_,a,b,card,conn,hc,hb,no,ab,?_,?_⟩
  · have pc : Fintype.card PetersenVertex = 10 := by decide +kernel
    rw [Fintype.card_sum,card,pc]
    omega
  · apply splice_one_defect G petersenGraph ab (by decide +kernel : petersenGraph.Adj c d)
      (by decide +kernel : z ≠ c) (by decide +kernel : z ≠ d) pm _ defect (mark.trans bmark.symm)
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y => exact four_mark hc pm cover he

end PetersenDefect
#print axioms PetersenDefect.marked_certificate
#print axioms PetersenDefect.residual_family_one_defect
