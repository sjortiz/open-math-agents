import G52

/-! Connectivity of the exact 52-vertex Petersen-coloring obstruction. -/

open SimpleGraph OMA.PetersenDisproof
namespace G52Matching

private def interiors : Fin 52 → List (Fin 52) := ![
[],
[],
[1],
[1, 2],
[],
[1],
[4],
[4],
[4, 6],
[4, 6, 8],
[4, 6, 8, 9],
[4, 6, 8, 9, 10],
[4, 6, 8],
[1, 2, 3, 16],
[4, 6, 8, 12],
[4, 6, 8, 12],
[1, 2, 3],
[1, 5],
[1, 5, 17],
[1, 5, 17, 18],
[1, 5, 17, 18, 19],
[1, 5, 17],
[39, 35, 34],
[1, 5, 17, 21],
[1, 5, 17, 21],
[1, 5, 17, 21, 23],
[1, 5, 17, 21, 23, 25],
[1, 5, 17, 21, 23, 25, 26],
[39, 35, 36, 40, 42, 46, 48],
[1, 5, 17, 21, 23, 25],
[1, 2, 3, 16, 51, 33],
[4, 6, 8, 9, 10, 11],
[1, 2, 3, 16, 51, 33, 30],
[1, 2, 3, 16, 51],
[39, 35],
[39],
[39, 35],
[39, 41],
[39, 41],
[],
[39, 35, 36],
[39],
[39, 35, 36, 40],
[39, 35, 36, 40, 42],
[4, 6, 8, 12, 14, 45],
[4, 6, 8, 12, 14],
[39, 35, 36, 40, 42],
[39, 41, 37, 50],
[39, 35, 36, 40, 42, 46],
[39, 41, 37, 50, 47],
[39, 41, 37],
[1, 2, 3, 16]]

set_option maxRecDepth 20000 in
private theorem valid : ∀ v : Fin 52, v≠0 → pathOk s(0,0) 0 v (interiors v)=true := by
  decide +kernel

theorem connected : G52.Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨0,fun v => ?_⟩
  by_cases zero : v=0
  · exact zero ▸ .rfl
  · exact (reaches_path (interiors v) (valid v zero)).mono (deleteEdges_le _)

end G52Matching
#print axioms G52Matching.connected
