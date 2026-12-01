import Splice

/-! Connectedness of the two-edge sum. -/

namespace StarMatching
open SimpleGraph

theorem splice_connected {V W : Type} {G : SimpleGraph V} {T : SimpleGraph W}
    (gconn : G.Connected) (tconn : T.Connected) (gbridge : G.IsBridgeless)
    (tbridge : T.IsBridgeless) {a b : V} {c d : W} (ab : G.Adj a b) (cd : T.Adj c d) :
    (splice G T a b c d).Connected := by
  let K := splice G T a b c d
  let l : G.deleteEdges {s(a,b)} →g K := {
    toFun := Sum.inl
    map_rel' := fun h => ⟨(deleteEdges_adj.mp h).1,by simpa only [Set.mem_singleton_iff] using
      (deleteEdges_adj.mp h).2⟩ }
  let r : T.deleteEdges {s(c,d)} →g K := {
    toFun := Sum.inr
    map_rel' := fun h => ⟨(deleteEdges_adj.mp h).1,by simpa only [Set.mem_singleton_iff] using
      (deleteEdges_adj.mp h).2⟩ }
  have gl := gconn.connected_delete_edge_of_not_isBridge (gbridge _ ab)
  have tr := tconn.connected_delete_edge_of_not_isBridge (tbridge _ cd)
  apply (connected_iff_exists_forall_reachable K).mpr
  refine ⟨Sum.inl a,?_⟩
  rintro (v|v)
  · exact (gl.preconnected a v).map l
  · have ac : K.Adj (Sum.inl a) (Sum.inr c) := ⟨trivial,Or.inl ⟨rfl,rfl⟩⟩
    exact ac.reachable.trans ((tr.preconnected c v).map r)

end StarMatching
#print axioms StarMatching.splice_connected
