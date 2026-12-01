import CubicColorCertificate
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! A ten-vertex non-three-edge-colorable cubic graph with a bridge. -/

namespace CubicBridgeWitness

open SimpleGraph

private def edges : List (Fin 10 × Fin 10) :=
  [(0,2), (0,3), (1,2), (1,3), (2,3), (0,4), (1,4),
   (5,7), (5,8), (6,7), (6,8), (7,8), (5,9), (6,9), (4,9)]

/-- Two copies of a tetrahedron with one edge subdivided, joined at the
subdivision vertices. -/
def graph : SimpleGraph (Fin 10) where
  Adj v w := (v,w) ∈ edges ∨ (w,v) ∈ edges
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel graph.Adj := fun v w =>
  inferInstanceAs (Decidable ((v,w) ∈ edges ∨ (w,v) ∈ edges))

theorem cubic : ∀ v, graph.degree v = 3 := by decide +kernel

private theorem bridge_adj : graph.Adj 4 9 := by decide +kernel

private theorem crossing : ∀ u v : Fin 10,
    graph.Adj u v → u.val < 5 → ¬ v.val < 5 → u = 4 ∧ v = 9 := by decide +kernel

private def left (v : Fin 5) : Fin 10 := ⟨v.val, by omega⟩

private theorem left_inj : Function.Injective left := fun _ _ h =>
  Fin.ext (congrArg (fun v : Fin 10 => v.val) h)

/-- A color different from the bridge color would give a perfect matching on
the five vertices of the left side, contradicting the handshaking lemma. -/
theorem not_three_edge_colorable : ¬ graph.lineGraph.Colorable 3 := by
  classical
  rintro ⟨color⟩
  let paint (v w : Fin 10) : Fin 3 :=
    if hv : graph.Adj v w then color ⟨s(v,w), hv⟩ else 0
  have paint_edge (v w) (hv : graph.Adj v w) :
      paint v w = color ⟨s(v,w), hv⟩ := dif_pos hv
  have paint_symm (v w) (hv : graph.Adj v w) : paint v w = paint w v := by
    rw [paint_edge v w hv, paint_edge w v hv.symm]
    exact congrArg color (Subtype.ext Sym2.eq_swap)
  have paint_inj (v : Fin 10) : Set.InjOn (paint v) (graph.neighborFinset v : Set (Fin 10)) := by
    intro x hx y hy heq
    have hx' := (graph.mem_neighborFinset v x).mp hx
    have hy' := (graph.mem_neighborFinset v y).mp hy
    by_contra hne
    have hadj : graph.lineGraph.Adj ⟨s(v,x), hx'⟩ ⟨s(v,y), hy'⟩ := by
      refine lineGraph_adj_iff_exists.mpr ⟨?_, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      intro same
      have hs := congrArg Subtype.val same
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact hne h
      · exact hne rfl
    apply color.valid hadj
    simpa only [paint_edge v x hx', paint_edge v y hy'] using heq
  have sees_every_color (v : Fin 10) : (graph.neighborFinset v).image (paint v) =
      Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (paint_inj v), card_neighborFinset_eq_degree, cubic v]
    rfl
  let c : Fin 3 := if paint 4 9 = 0 then 1 else 0
  have hc : paint 4 9 ≠ c := by
    unfold c
    split <;> simp_all
  let M : SimpleGraph (Fin 5) := {
    Adj := fun v w => graph.Adj (left v) (left w) ∧ paint (left v) (left w) = c
    symm := ⟨fun v w h => ⟨h.1.symm, (paint_symm (left v) (left w) h.1).symm.trans h.2⟩⟩
    loopless := ⟨fun v h => graph.loopless.irrefl (left v) h.1⟩ }
  have degree_one (v : Fin 5) : M.degree v = 1 := by
    have hc_mem : c ∈ (graph.neighborFinset (left v)).image (paint (left v)) :=
      sees_every_color (left v) ▸ Finset.mem_univ c
    obtain ⟨w, hmem, hcolor⟩ := Finset.mem_image.mp hc_mem
    have hvw := (graph.mem_neighborFinset (left v) w).mp hmem
    have hleft : w.val < 5 := by
      by_contra hw
      obtain ⟨hv, rfl⟩ := crossing (left v) w hvw v.isLt hw
      exact hc (hv ▸ hcolor)
    let w' : Fin 5 := ⟨w.val, hleft⟩
    have hcast : left w' = w := Fin.ext rfl
    rw [← card_neighborFinset_eq_degree]
    apply Finset.card_eq_one_iff_existsUnique.mpr
    refine ⟨w', (M.mem_neighborFinset v w').mpr ?_, ?_⟩
    · change graph.Adj (left v) (left w') ∧ paint (left v) (left w') = c
      rw [hcast]
      exact ⟨hvw, hcolor⟩
    · intro z hz
      have hz' : graph.Adj (left v) (left z) ∧ paint (left v) (left z) = c :=
        (M.mem_neighborFinset v z).mp hz
      apply left_inj
      rw [hcast]
      exact paint_inj (left v) ((graph.mem_neighborFinset (left v) (left z)).mpr hz'.1)
        hmem (hz'.2.trans hcolor.symm)
  have hs := M.sum_degrees_eq_twice_card_edges
  simp only [degree_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hs
  omega

theorem nonempty : ∃ w, CubicProofLanguage.language w = true := by
  refine ⟨CubicProofLanguage.encode graph, (CubicProofLanguage.language_spec _).mpr ?_⟩
  exact (CubicProofLanguage.accepts_encode_iff graph).mpr ⟨cubic, not_three_edge_colorable⟩

#print axioms cubic
#print axioms not_three_edge_colorable
#print axioms nonempty

end CubicBridgeWitness
