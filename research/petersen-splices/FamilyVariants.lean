import FourSixFamily
import FourConsequences

/-! Berge and Fan–Raspaud witnesses on the connected residual family. -/

open SimpleGraph BergeFulkersonConjecture OMA.PetersenDisproof StarMatching
namespace G52Matching

theorem residual_family_variants (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 52+4*n ∧ G.Connected ∧ IsCubic G ∧ G.IsBridgeless ∧
      (¬ ∃ φ, StarMap G petersenGraph φ) ∧
      (∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet) ∧
      ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet) := by
  classical
  obtain ⟨V,_,_,G,_,size,conn,hc,hb,no,_,F,pm,cover,_⟩ := residual_family_four_six n
  refine ⟨V,_,_,G,_,size,conn,hc,hb,no,?_,four_fan_raspaud hc pm cover⟩
  let idx : Fin 5 → Fin 4 := Fin.lastCases 0 id
  refine ⟨fun i => F (idx i),fun i => pm _,fun e he => ?_⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (cover e he)
  exact ⟨i.castSucc,by simpa [idx] using (Finset.mem_filter.mp hi).2⟩

end G52Matching

#print axioms G52Matching.residual_family_variants
