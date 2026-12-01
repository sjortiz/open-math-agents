import G52Four
import G52Residual
import G52Connected
import K4Block
import SpliceConnected
import SpliceRestriction
import CoverDegree

/-! Connected members of the Berge–Fulkerson residual in every order 52+4n. -/

open SimpleGraph BergeFulkersonConjecture OMA.PetersenDisproof StarMatching
namespace G52Matching

/-- A full hypothesis/conclusion witness for the residual of the merged
Petersen split, together with connectedness and its vertex count. -/
theorem residual_family_four_six (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V=52+4*n ∧ G.Connected ∧ IsCubic G ∧ G.IsBridgeless ∧
      (¬ ∃ φ, StarMap G petersenGraph φ) ∧
      (∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M) ∧
      ∃ F : Fin 4 → G.Subgraph, (∀ i, (F i).IsPerfectMatching) ∧
        (∀ e∈G.edgeSet, 0 < StarMatching.multiplicity F e) ∧
        ∃ a b : V, G.Adj a b ∧ StarMatching.multiplicity F s(a,b)=1 := by
  classical
  induction n with
  | zero =>
    obtain ⟨F,pm,allEdges,mark⟩ := G52Four.data
    exact ⟨Fin 52,inferInstance,inferInstance,G52,inferInstance,by decide,connected,cubic,
      bridgeless,no_petersen,six_cover,F,pm,allEdges,0,1,by decide,mark⟩
  | succ n ih =>
    obtain ⟨V,_,_,G,_,card,conn,hc,hb,no,⟨M,cover⟩,F₀,pm,allEdges,a,b,ab,mark⟩ := ih
    let K := splice G K4 a b 0 1
    let _ : DecidableRel K.Adj := Classical.decRel _
    have cd : K4.Adj 0 1 := by decide
    obtain ⟨F,hF⟩ := block_six
    obtain ⟨L,hL⟩ := splice_cover G K4 ab cd cover hF
    obtain ⟨F₁,pm₁,all₁,_,carry⟩ := splice_four_K4 G ab pm allEdges (Or.inl mark)
    have coverK : IsPerfectMatchingCover K 6 2 L := hL
    have connK : K.Connected := splice_connected conn (by
      apply (connected_iff_exists_forall_reachable K4).mpr
      refine ⟨0,fun x => ?_⟩
      by_cases eq : (0 : Fin 4)=x
      · exact eq ▸ .rfl
      · exact (show K4.Adj 0 x from eq).reachable) hb
      (cover_bridgeless hF (by decide) (by decide)) ab cd
    refine ⟨V ⊕ Fin 4,inferInstance,inferInstance,K,inferInstance,?_,connK,?_,
      cover_bridgeless coverK (by decide) (by decide),?_,⟨L,coverK⟩,F₁,pm₁,all₁,
      Sum.inr 2,Sum.inr 3,?_,carry.trans mark⟩
    · rw [Fintype.card_sum,Fintype.card_fin,card]; omega
    · intro x
      have degree := cover_degree coverK x
      omega
    · rintro ⟨φ,hφ⟩
      exact no (restrict_petersen G K4 a b 0 1 ((cover.1 0).even_card) ab hφ)
    · exact ⟨(by decide : K4.Adj 2 3),(by decide : s((2 : Fin 4),3)≠s(0,1))⟩

end G52Matching
#print axioms G52Matching.residual_family_four_six
