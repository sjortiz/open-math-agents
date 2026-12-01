import StarMatching
import Mathlib

/-! Local degree is determined by the size and multiplicity of a uniform matching cover. -/

namespace StarMatching
open SimpleGraph Finset BergeFulkersonConjecture

theorem cover_degree {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k m : ℕ} {M : Fin k → G.Subgraph} (cover : IsPerfectMatchingCover G k m M) (x : V) :
    G.degree x*m=k := by
  classical
  let S := G.neighborFinset x
  have count_i (i : Fin k) : ∑ y ∈ S, (if (M i).Adj x y then 1 else 0 : ℕ)=1 := by
    obtain ⟨z,hz,uniq⟩ := Subgraph.isPerfectMatching_iff.mp (cover.1 i) x
    have hzS : z∈S := (G.mem_neighborFinset ..).mpr ((M i).adj_sub hz)
    have iff (y : V) : (M i).Adj x y ↔ y=z := ⟨uniq y,fun eq => eq ▸ hz⟩
    simp [iff,hzS]
  have count_e (y : V) (hy : y∈S) : ∑ i : Fin k, (if (M i).Adj x y then 1 else 0 : ℕ)=m := by
    have eq := cover.2 s(x,y) ((G.mem_neighborFinset ..).mp hy)
    simpa only [Finset.sum_boole,Nat.cast_id,Subgraph.mem_edgeSet] using eq
  calc G.degree x * m = ∑ y ∈ S, m := by simp [S,card_neighborFinset_eq_degree]
    _ = ∑ y ∈ S, ∑ i : Fin k, (if (M i).Adj x y then 1 else 0 : ℕ) :=
      Finset.sum_congr rfl (fun y hy => (count_e y hy).symm)
    _ = ∑ i : Fin k, ∑ y ∈ S, (if (M i).Adj x y then 1 else 0 : ℕ) := Finset.sum_comm
    _ = k := by simp [count_i]

end StarMatching
#print axioms StarMatching.cover_degree
