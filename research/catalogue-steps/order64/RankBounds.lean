import CliqueExchange
import RegisteredLone

/-! Rank bounds for the two registered 64-vertex critical-core cases. -/

open SimpleGraph Finset
open scoped Classical
namespace CliqueRankBounds
open CliqueLoneDegree

/-- Even max lone degree six suffices at every order at least 64. -/
theorem degree_six_from_64 {n : ℕ} (G : SimpleGraph (Fin n))
    (h4 : G.CliqueFree 4) (hn : 64 ≤ n) (hH : Erdos151.H n ≤ 13)
    (lone : ∀ v, (loneN G v).card ≤ 6) :
    G.cliqueTransversalNumber ≤ n-Erdos151.H n := by
  classical
  by_contra! bad
  have deg (v) : G.degree v ≤ 12 := by
    let N := G.neighborFinset v
    have cover : G.IsCliqueTransversal Nᶜ := by
      intro K hK
      by_contra! fail
      have adj {z} (hz : z ∈ K) : G.Adj v z := (G.mem_neighborFinset _ _).mp (notMem_compl.mp (fail _ hz))
      have hc : G.IsClique (insert v K : Finset _) := by
        rw [coe_insert,isClique_insert]
        exact ⟨hK.1.1,fun _ hz _ => adj hz⟩
      have hx := hK.1.le_of_ge hc (subset_insert v K) (mem_insert_self v K)
      exact G.irrefl (adj hx)
    have ub : G.cliqueTransversalNumber ≤ Nᶜ.card := Nat.sInf_le ⟨_,cover,rfl⟩
    simp only [N,card_compl,Fintype.card_fin,G.card_neighborFinset_eq_degree] at ub
    omega
  by_cases split : ∀ x y, G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2
  · exact (Nat.not_lt_of_ge (TwoTriangles.transversal_of_two_triangles G split)) bad
  push Not at split
  obtain ⟨x,y,adj,book⟩ := split
  obtain ⟨T,tc,ti⟩ := book_forces_nine G h4 hn deg x y adj book
  obtain ⟨S,hs⟩ := G.maximumIndepSet_exists
  have hm := hs.maximum T ti
  have sc := G.maximumIndepSet_card_eq_indepNum S hs
  have inc := RegisteredLone.incidence n G h4 12 (by omega) S hs.isIndepSet
  have cap := sum_le_sum (s := S) (fun v _ => lone v)
  simp only [sum_const,smul_eq_mul] at cap
  change 2*n+13*S.card+(12-G.indepNum)+_ ≤ 192+∑ v ∈ S, (loneN G v).card at inc
  omega

/-- In the H2 sibling the support has at most 45 vertices. -/
theorem support_at_most_45 (G C : SimpleGraph (Fin 64)) (sub : C ≤ G) (h4 : G.CliqueFree 4)
    (bad : 51 < G.cliqueTransversalNumber) (badC : ¬ ∃ c, Split C c)
    (crit : ∀ e ∈ C.edgeSet, ∃ c, Split (C.deleteEdges {e}) c)
    (minC : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (small : ∀ v, 0 < C.degree v → G.degree v < 12) :
    (univ.filter (fun v => 0 < C.degree v)).card ≤ 45 := by
  by_contra! large
  let U := univ.filter (fun v => 0 < C.degree v)
  have deg (v) (hv : v ∈ U) : G.degree v ≤ 11 := by have := small v (mem_filter.mp hv).2; omega
  have lone (v) (hv : v ∈ U) : (loneN G v).card ≤ 3 := by
    have := core_degree_lone G C sub badC crit v
    have := minC v (mem_filter.mp hv).2
    have := deg v hv
    omega
  obtain ⟨I,hi,ic,ii⟩ := independent_on_carrier G h4 U 11 7 deg (by
    change (11+4)*(7-1) < 2*(univ.filter _).card; omega)
  have inc := RegisteredLone.incidence 64 G h4 12 (by omega) I ii
  have cap := sum_le_sum (s := I) (fun v hv => lone v (hi hv))
  simp only [sum_const,smul_eq_mul,ic] at cap
  change 2*64+13*I.card+(12-G.indepNum)+_ ≤ 192+∑ v ∈ I, (loneN G v).card at inc
  omega

#print axioms degree_six_from_64
#print axioms support_at_most_45
end CliqueRankBounds
