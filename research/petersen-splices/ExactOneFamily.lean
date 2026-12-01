import DefectFamily
import RightRestriction
import PetersenObstruction

/-! Joint certificate, extending G52Matching.residual_family_no_four with the explicit one-defect cover on its very same splice. -/
open SimpleGraph BergeFulkersonConjecture StarMatching
namespace G52Matching

theorem residual_family_exact_one (r : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 62+4*r ∧ G.Connected ∧ IsCubic G ∧ G.IsBridgeless ∧
      (¬ ∃ φ, StarMap G petersenGraph φ) ∧
      (∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M) ∧
      (∃ F : Fin 5 → G.Subgraph, (∀ i, (F i).IsPerfectMatching) ∧
        ∀ e∈G.edgeSet, ∃ i, e∈(F i).edgeSet) ∧
      (∃ z, ∃ F : Fin 4 → G.Subgraph, OneTriangle.OneDefect G z F) ∧
      ¬ ∃ F : Fin 4 → G.Subgraph, (∀ i, (F i).IsPerfectMatching) ∧
        ∀ e∈G.edgeSet, ∃ i, e∈(F i).edgeSet := by
  classical
  obtain ⟨V,_,_,G,_,card,conn,hc,hb,no,⟨M,cover⟩,A,pm,allEdges,a,b,ab,mark⟩ :=
    residual_family_four_six r
  let c := PetersenSplice.leftVertex
  let d := PetersenSplice.rightVertex
  have cd : petersenGraph.Adj c d := by decide
  let K := splice G petersenGraph a b c d
  let _ : DecidableRel K.Adj := Classical.decRel _
  obtain ⟨N,hN⟩ := PetersenBaseCertificate.petersen_six_double_cover
  obtain ⟨L,hL⟩ := splice_cover G petersenGraph ab cd cover hN
  have full : IsPerfectMatchingCover K 6 2 L := hL
  have even := (cover.1 0).even_card
  refine ⟨V ⊕ PetersenVertex,inferInstance,inferInstance,K,inferInstance,?_,
    splice_connected conn PetersenSplice.joined hb (cover_bridgeless hN (by decide) (by decide)) ab cd,
    ?_,cover_bridgeless full (by decide) (by decide),?_,⟨L,full⟩,?_,?_,?_⟩
  · have ten : Fintype.card PetersenVertex=10 := by decide
    rw [Fintype.card_sum,card,ten]; omega
  · intro x
    have deg := cover_degree full x
    omega
  · rintro ⟨φ,hφ⟩
    exact no (restrict_petersen G petersenGraph a b c d even ab hφ)
  · refine ⟨fun i => L i.castSucc,fun i => full.1 _,?_⟩
    intro e he
    by_contra! miss
    let S := Finset.univ.filter (fun i => e ∈ (L i).edgeSet)
    have sub : S ⊆ {Fin.last 5} := by
      intro i hi
      induction i using Fin.lastCases with
      | last => simp
      | cast j => exact (miss j ((Finset.mem_filter.mp hi).2)).elim
    have hi := Finset.card_le_card sub
    have lo : S.card = 2 := full.2 e he
    simp only [Finset.card_singleton] at hi
    omega
  · obtain ⟨B,defect,bmark⟩ := PetersenDefect.marked_certificate
    refine ⟨.inr PetersenDefect.z, ?_⟩
    apply OneTriangle.splice_one_defect G petersenGraph ab cd
      (by decide +kernel : PetersenDefect.z ≠ c) (by decide +kernel : PetersenDefect.z ≠ d)
      pm _ defect (mark.trans bmark.symm)
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y => exact four_mark hc pm allEdges he
  · rintro ⟨F,pm,edges⟩
    exact PetersenSplice.no_four (restrict_right_cover F cd even pm edges)

end G52Matching
#print axioms G52Matching.residual_family_exact_one
