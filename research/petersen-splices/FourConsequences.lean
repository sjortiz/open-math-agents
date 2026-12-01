import K4Block

/-! Four perfect matchings covering a cubic graph give a Fan--Raspaud triple
and allow every edge to be used for the K4 extension. -/

open SimpleGraph Finset BergeFulkersonConjecture
namespace StarMatching

/-- Double counting at one vertex for arbitrary perfect matching families. -/
theorem sum_multiplicity {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {F : Fin k → G.Subgraph} (pm : ∀ i, (F i).IsPerfectMatching) (x : V) :
    ∑ y ∈ G.neighborFinset x, multiplicity F s(x,y)=k := by
  classical
  let S := G.neighborFinset x
  have count_i (i : Fin k) : ∑ y ∈ S, (if (F i).Adj x y then 1 else 0 : ℕ)=1 := by
    obtain ⟨z,hz,uniq⟩ := Subgraph.isPerfectMatching_iff.mp (pm i) x
    have hzS : z∈S := (G.mem_neighborFinset ..).mpr ((F i).adj_sub hz)
    have iff (y : V) : (F i).Adj x y ↔ y=z := ⟨uniq y,fun eq => eq ▸ hz⟩
    simp [iff,hzS]
  calc ∑ y ∈ S, multiplicity F s(x,y) =
      ∑ y ∈ S, ∑ i : Fin k, (if (F i).Adj x y then 1 else 0 : ℕ) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [multiplicity_mk]
          simp only [Finset.sum_boole,Nat.cast_id]
    _ = ∑ i : Fin k, ∑ y ∈ S, (if (F i).Adj x y then 1 else 0 : ℕ) := Finset.sum_comm
    _ = k := by simp [count_i]

/-- A k-cover has at most k-d+1 occurrences at an edge touching a vertex
of degree d. -/
theorem multiplicity_bound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {F : Fin k → G.Subgraph} (pm : ∀ i, (F i).IsPerfectMatching)
    (cover : ∀ e∈G.edgeSet, 0 < multiplicity F e) {x y : V} (xy : G.Adj x y) :
    multiplicity F s(x,y) + (G.degree x - 1) ≤ k := by
  classical
  let S := G.neighborFinset x
  have mem : y∈S := (G.mem_neighborFinset ..).mpr xy
  have le : ∑ _z ∈ S.erase y, 1 ≤ ∑ z ∈ S.erase y, multiplicity F s(x,z) := by
    apply Finset.sum_le_sum
    intro z hz
    exact cover _ ((G.mem_neighborFinset x z).mp (Finset.mem_erase.mp hz).2)
  have eq := Finset.sum_erase_add S (fun z => multiplicity F s(x,z)) mem
  rw [sum_multiplicity pm x] at eq
  simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem mem] at le
  have cd : S.card=G.degree x := card_neighborFinset_eq_degree _ _
  omega

/-- In a cubic graph with a four-matching cover, every marked multiplicity is
one or two. -/
theorem four_mark {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (cubic : IsCubic G) {F : Fin 4 → G.Subgraph}
    (pm : ∀ i, (F i).IsPerfectMatching) (cover : ∀ e∈G.edgeSet, 0 < multiplicity F e)
    {x y : V} (xy : G.Adj x y) :
    multiplicity F s(x,y)=1 ∨ multiplicity F s(x,y)=2 := by
  have hi := multiplicity_bound pm cover xy
  rw [cubic x] at hi
  have lo := cover s(x,y) xy
  omega

/-- Four perfect matchings covering a cubic graph supply the exact Fan–Raspaud
conclusion. Any chosen three different matching indices work. -/
theorem four_fan_raspaud {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (cubic : IsCubic G) {F : Fin 4 → G.Subgraph}
    (pm : ∀ i, (F i).IsPerfectMatching) (cover : ∀ e∈G.edgeSet, 0 < multiplicity F e) :
    ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet) := by
  classical
  refine ⟨fun i => F i.castSucc,fun _ => pm _,?_⟩
  intro e hit
  induction e using Sym2.inductionOn with | _ x y =>
    have xy : G.Adj x y := (F 0).adj_sub hit.1
    have hi := four_mark cubic pm cover xy
    let S := Finset.univ.filter (fun i => s(x,y) ∈ (F i).edgeSet)
    have le : ({0,1,2} : Finset (Fin 4)) ⊆ S := by
      intro i h
      simp only [mem_insert,mem_singleton] at h
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,h.elim (fun t => t ▸ hit.1)
        (fun t => t.elim (fun h => h ▸ hit.2.1) (fun h => h ▸ hit.2.2))⟩
    have low := Finset.card_le_card le
    have card : ({0,1,2} : Finset (Fin 4)).card=3 := by decide
    change _ ≤ multiplicity F s(x,y) at low
    omega

end StarMatching
#print axioms StarMatching.sum_multiplicity
#print axioms StarMatching.multiplicity_bound
#print axioms StarMatching.four_mark
#print axioms StarMatching.four_fan_raspaud
