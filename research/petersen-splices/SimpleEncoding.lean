import OMAStatements.S_arxiv_2504_19201

/-! Finite labels for a simple graph and the parity-cover convention of Conjecture 8. -/

open OMA.S_arxiv_2504_19201 SimpleGraph

namespace TriangleTransfer.SimpleEncoding
variable {V : Type} {n m : ℕ}

/-- Four parity subgraphs in the exact finite language of the registered conjecture. -/
def IsParityCover (G : Graph (Fin n) (Fin m)) (J : Fin 4 → Set (Fin m)) : Prop :=
  (∀ i, J i ⊆ G.edgeSet) ∧
  (∀ i, ∀ x ∈ G.vertexSet, Odd (degreeIn G (J i) x)) ∧
  ∀ d ∈ G.edgeSet, (∃ i, d ∈ J i) ∧ {i : Fin 4 | d ∈ J i}.ncard ≤ 2

/-- Number the vertices and unordered pairs. Labels of pairs outside the graph remain unused. -/
def indexed (G : SimpleGraph V) (v : Fin n ≃ V) (e : Fin m ≃ Sym2 V) :
    Graph (Fin n) (Fin m) where
  vertexSet := Set.univ
  edgeSet := {j | e j ∈ G.edgeSet}
  IsLink j x y := e j = s(v x,v y) ∧ G.Adj (v x) (v y)
  isLink_symm := by
    intro j hj
    refine ⟨fun _ _ h => ⟨?_,h.2.symm⟩⟩
    rw [Sym2.eq_swap]; exact h.1
  eq_or_eq_of_isLink_of_isLink := by
    intro j x y a b h k
    rcases Sym2.eq_iff.mp (h.1.symm.trans k.1) with first | second
    · exact Or.inl (v.injective first.1)
    · exact Or.inr (v.injective second.1)
  edge_mem_iff_exists_isLink := by
    intro j
    obtain ⟨⟨x,y⟩,eq⟩ := Sym2.mk_surjective (e j)
    change s(x,y) = e j at eq
    constructor
    · intro hj
      refine ⟨v.symm x,v.symm y,?_,?_⟩
      · simpa using eq.symm
      · change e j ∈ G.edgeSet at hj
        simpa [←eq] using hj
    · rintro ⟨x,y,h,adj⟩
      change e j ∈ G.edgeSet
      rw [h]
      exact adj

/-- Local degrees in a spanning subgraph agree in the two encodings. -/
theorem degree_indexed (G : SimpleGraph V) (v : Fin n ≃ V) (e : Fin m ≃ Sym2 V)
    (M : G.Subgraph) (x : Fin n) :
    degreeIn (indexed G v e) (e ⁻¹' M.edgeSet) x = (M.neighborSet (v x)).ncard := by
  let f (y : V) : Fin m := e.symm s(v x,y)
  have inj : Function.Injective f := fun a b h => Sym2.congr_right.mp (e.symm.injective h)
  have eq : (indexed G v e).incidenceSet x ∩ (e ⁻¹' M.edgeSet) =
      f '' M.neighborSet (v x) := by
    ext j
    constructor
    · rintro ⟨⟨w,link⟩,mem⟩
      change e j = s(v x,v w) ∧ _ at link
      change e j ∈ M.edgeSet at mem
      refine ⟨v w,?_,?_⟩
      · rw [link.1] at mem
        exact mem
      · apply e.injective
        simp [f,link.1]
    · rintro ⟨y,hy,rfl⟩
      change M.Adj (v x) y at hy
      refine ⟨⟨v.symm y,?_,?_⟩,?_⟩
      · simp [f]
      · simpa using M.adj_sub hy
      · change e (e.symm _) ∈ M.edgeSet
        simpa using (show s(v x,y) ∈ M.edgeSet from hy)
  unfold degreeIn
  rw [eq,Set.ncard_image_of_injective _ inj]

private def recover (G : SimpleGraph V) (e : Fin m ≃ Sym2 V) (J : Set (Fin m)) : G.Subgraph where
  verts := Set.univ
  Adj x y := G.Adj x y ∧ e.symm s(x,y) ∈ J
  adj_sub := And.left
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => ⟨h.1.symm,by simpa only [Sym2.eq_swap] using h.2⟩⟩

private lemma recover_eq (G : SimpleGraph V) (v : Fin n ≃ V) (e : Fin m ≃ Sym2 V)
    (J : Set (Fin m)) (sub : J ⊆ (indexed G v e).edgeSet) :
    e ⁻¹' (recover G e J).edgeSet = J := by
  ext j
  obtain ⟨⟨x,y⟩,eq⟩ := Sym2.mk_surjective (e j)
  change s(x,y) = e j at eq
  change e j ∈ (recover G e J).edgeSet ↔ _
  rw [←eq,Subgraph.mem_edgeSet]
  change (G.Adj x y ∧ e.symm s(x,y) ∈ J) ↔ j ∈ J
  rw [eq,e.symm_apply_apply]
  exact ⟨And.right, fun hj => ⟨(show s(x,y) ∈ G.edgeSet from eq ▸ sub hj),hj⟩⟩

/-- A zero-defect indexed cover gives four genuine perfect matchings of the simple graph. -/
theorem perfect_of_degree_one (G : SimpleGraph V) (v : Fin n ≃ V) (e : Fin m ≃ Sym2 V)
    (J : Fin 4 → Set (Fin m))
    (sub : ∀ i, J i ⊆ (indexed G v e).edgeSet)
    (ones : ∀ i x, degreeIn (indexed G v e) (J i) x = 1)
    (covers : ∀ j ∈ (indexed G v e).edgeSet, ∃ i, j ∈ J i) :
    ∃ F : Fin 4 → G.Subgraph, (∀ i, (F i).IsPerfectMatching) ∧
      ∀ d ∈ G.edgeSet, ∃ i, d ∈ (F i).edgeSet := by
  let F i := recover G e (J i)
  have eq i := recover_eq G v e (J i) (sub i)
  refine ⟨F,?_,?_⟩
  · intro i
    apply Subgraph.isPerfectMatching_iff.mpr
    intro x
    have count := degree_indexed G v e (F i) (v.symm x)
    rw [v.apply_symm_apply,eq i,ones] at count
    obtain ⟨y,hy⟩ := Set.ncard_eq_one.mp count.symm
    have iff (w : V) : (F i).Adj x w ↔ w = y := by
      change w ∈ (F i).neighborSet x ↔ _
      simp [hy]
    exact ⟨y,(iff _).mpr rfl,fun w => (iff w).mp⟩
  · intro d hd
    have de : e.symm d ∈ (indexed G v e).edgeSet := by
      change e (e.symm d) ∈ G.edgeSet
      simpa
    obtain ⟨i,hi⟩ := covers _ de
    rw [←eq i] at hi
    exact ⟨i,by simpa using hi⟩

/-- The registered degree counts the simple graph's incident edges. -/
theorem incidence_size (G : SimpleGraph V) (v : Fin n ≃ V) (e : Fin m ≃ Sym2 V) (x : Fin n) :
    ((indexed G v e).incidenceSet x).ncard = (G.neighborSet (v x)).ncard := by
  have deg := degree_indexed G v e (⊤ : G.Subgraph) x
  have sub : (indexed G v e).incidenceSet x ⊆ e ⁻¹' (⊤ : G.Subgraph).edgeSet := by
    intro j hj
    have mem := (indexed G v e).incidenceSet_subset_edgeSet x hj
    change e j ∈ G.edgeSet at mem
    simpa using mem
  unfold degreeIn at deg
  rw [Set.inter_eq_left.mpr sub] at deg
  exact deg

private theorem incidence_preimage (G : SimpleGraph V) (v : Fin n ≃ V) (e : Fin m ≃ Sym2 V)
    (x : Fin n) :
    (indexed G v e).incidenceSet x = e ⁻¹' G.incidenceSet (v x) := by
  ext j
  constructor
  · rintro ⟨y,eq,adj⟩
    change e j ∈ G.incidenceSet (v x)
    rw [eq]
    exact G.mk'_mem_incidenceSet_left_iff.mpr adj
  · intro hj
    change e j ∈ G.incidenceSet (v x) at hj
    obtain ⟨y,eq⟩ := Sym2.mem_iff_exists.mp hj.2
    have adj : G.Adj (v x) y := G.mk'_mem_incidenceSet_left_iff.mp (eq ▸ hj)
    refine ⟨v.symm y,?_,?_⟩ <;> simpa

/-- A local bijection of indexed stars gives a local bijection of the original simple stars. -/
theorem coloring [Fintype V] [DecidableEq V] {W : Type} [Fintype W] [DecidableEq W]
    {a b : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin n ≃ V) (e : Fin m ≃ Sym2 V)
    (T : SimpleGraph W) [DecidableRel T.Adj] (stars : Fin a → Finset (Fin b))
    (w : Fin a → W) (edge : Fin b → Sym2 W) (inj : Function.Injective edge)
    (target : ∀ y, (stars y).image edge = T.incidenceFinset (w y))
    (h : ∃ (φ : Fin m → Fin b) (c : Fin n → Fin a), ∀ x ∈ (indexed G v e).vertexSet,
      φ '' (indexed G v e).incidenceSet x = ↑(stars (c x)) ∧
        Set.InjOn φ ((indexed G v e).incidenceSet x)) :
    ∃ f : Sym2 V → Sym2 W, ∀ x : V, ∃ y : W,
      (G.incidenceFinset x).image f = T.incidenceFinset y ∧
      Set.InjOn f (G.incidenceFinset x : Set (Sym2 V)) := by
  obtain ⟨φ,c,h⟩ := h
  let f (d : Sym2 V) := edge (φ (e.symm d))
  refine ⟨f,fun x => ⟨w (c (v.symm x)),?_,?_⟩⟩
  · obtain ⟨eq,_⟩ := h (v.symm x) (Set.mem_univ _)
    rw [incidence_preimage,v.apply_symm_apply] at eq
    apply Finset.coe_injective
    rw [Finset.coe_image,SimpleGraph.coe_incidenceFinset,←target,Finset.coe_image,←eq]
    change (edge ∘ φ ∘ e.symm) '' G.incidenceSet x = _
    rw [Set.image_comp,Set.image_comp,Equiv.image_symm_eq_preimage]
  · obtain ⟨_,injφ⟩ := h (v.symm x) (Set.mem_univ _)
    rw [incidence_preimage,v.apply_symm_apply] at injφ
    rw [SimpleGraph.coe_incidenceFinset]
    intro d hd j hj eq
    have mem (k : Sym2 V) (hk : k ∈ G.incidenceSet x) :
        e.symm k ∈ e ⁻¹' G.incidenceSet x := by simpa
    exact e.symm.injective (injφ (mem d hd) (mem j hj) (inj eq))

/-- Relabelling a finite simple graph creates no loops. -/
theorem loopless (G : SimpleGraph V) (v : Fin n ≃ V) (e : Fin m ≃ Sym2 V) :
    ∀ j x, ¬ (indexed G v e).IsLoopAt j x := fun _ _ h => h.2.ne rfl

/-- A cut of size one in the indexed graph would give a bridge of the simple graph. -/
theorem bridgeless (G : SimpleGraph V) (v : Fin n ≃ V) (e : Fin m ≃ Sym2 V)
    (hb : ∀ d ∈ G.edgeSet, ¬ G.IsBridge d) : Bridgeless (indexed G v e) := by
  classical
  intro S hS
  let cut : Set (Fin m) := {j | ∃ x ∈ S, ∃ y ∉ S, (indexed G v e).IsLink j x y}
  obtain ⟨j,eq⟩ := Set.ncard_eq_one.mp (show cut.ncard = 1 from hS)
  obtain ⟨x,hx,y,hy,hj⟩ := (show j ∈ cut from eq ▸ Set.mem_singleton _)
  change e j = s(v x,v y) ∧ G.Adj (v x) (v y) at hj
  have reach : (G.deleteEdges {s(v x,v y)}).Reachable (v x) (v y) :=
    Classical.not_not.mp (hb _ (G.mem_edgeSet.mpr hj.2))
  have step {a b : V} (ha : v.symm a ∈ S) (h : (G.deleteEdges {s(v x,v y)}).Adj a b) :
      v.symm b ∈ S := by
    by_contra hOut
    have pair : e.symm s(a,b) ∈ cut := by
      refine ⟨v.symm a,ha,v.symm b,hOut,?_,?_⟩
      · simp
      · simpa using h.1
    have equal : e.symm s(a,b) = j := Set.mem_singleton_iff.mp (eq ▸ pair)
    have ends : s(a,b) = s(v x,v y) := by
      rw [←hj.1,←equal,e.apply_symm_apply]
    exact (SimpleGraph.deleteEdges_adj.mp h).2 (Set.mem_singleton_iff.mpr ends)
  have propagate {a b : V} (walk : (G.deleteEdges {s(v x,v y)}).Walk a b) :
      v.symm a ∈ S → v.symm b ∈ S := by
    induction walk with
    | nil => exact id
    | cons h _ ih => exact fun inside => ih (step inside h)
  exact hy (by simpa using propagate reach.some (by simpa using hx))

/-- If four perfect matchings cannot cover the simple graph, every cubic parity cover has a defect. -/
theorem positive_of_no_four (G : SimpleGraph V) (v : Fin n ≃ V) (e : Fin m ≃ Sym2 V)
    (cubic : ∀ x, (G.neighborSet x).ncard = 3)
    (none : ¬ ∃ F : Fin 4 → G.Subgraph, (∀ i, (F i).IsPerfectMatching) ∧
      ∀ d ∈ G.edgeSet, ∃ i, d ∈ (F i).edgeSet) :
    ∀ J, IsParityCover (indexed G v e) J →
      0 < {x : Fin n | ∃ i, degreeIn (indexed G v e) (J i) x = 3}.ncard := by
  classical
  intro J hJ
  apply (Set.ncard_pos (Set.toFinite _)).mpr
  by_contra empty
  apply none
  apply perfect_of_degree_one G v e J hJ.1 ?_ (fun j hj => (hJ.2.2 j hj).1)
  intro i x
  have bound : degreeIn (indexed G v e) (J i) x ≤ 3 :=
    (Set.ncard_le_ncard Set.inter_subset_left).trans_eq ((incidence_size G v e x).trans (cubic _))
  have ne : degreeIn (indexed G v e) (J i) x ≠ 3 := fun h => empty ⟨x,i,h⟩
  obtain ⟨k,hk⟩ := hJ.2.1 i x (Set.mem_univ _)
  omega

/-- Transfer a cover whose only exceptional incidence is a single cubic star. -/
theorem of_one_defect (G : SimpleGraph V) (v : Fin n ≃ V) (e : Fin m ≃ Sym2 V)
    (z : V) (M : Fin 4 → G.Subgraph) (cubic : (G.neighborSet z).ncard = 3)
    (ordinary : ∀ i x, i ≠ 0 ∨ x ≠ z → ∃! y, (M i).Adj x y)
    (special : ∀ y, G.Adj z y → (M 0).Adj z y)
    (cover : ∀ d ∈ G.edgeSet, (∃ i, d ∈ (M i).edgeSet) ∧
      {i : Fin 4 | d ∈ (M i).edgeSet}.ncard ≤ 2) :
    ∃ J, IsParityCover (indexed G v e) J ∧
      {x : Fin n | ∃ i, degreeIn (indexed G v e) (J i) x = 3} = {v.symm z} := by
  classical
  let J i := e ⁻¹' (M i).edgeSet
  have degree (i : Fin 4) (x : Fin n) :
      degreeIn (indexed G v e) (J i) x = (if i = 0 ∧ v x = z then 3 else 1) := by
    rw [degree_indexed]
    split_ifs with h
    · obtain ⟨rfl,h⟩ := h
      rw [h]
      have eq : (M 0).neighborSet z = G.neighborSet z :=
        Set.Subset.antisymm ((M 0).neighborSet_subset z) (fun _ hy => special _ hy)
      rw [eq,cubic]
    · obtain ⟨y,hy,unique⟩ := ordinary i (v x) (by tauto)
      apply Set.ncard_eq_one.mpr
      refine ⟨y,Set.ext (fun w => ?_)⟩
      exact ⟨fun hw => unique w hw,fun hw => (Set.mem_singleton_iff.mp hw) ▸ hy⟩
  refine ⟨J,⟨fun i _ hj => (M i).edgeSet_subset hj,?_,fun d hd => cover (e d) hd⟩,?_⟩
  · intro i x _
    rw [degree]; split <;> decide
  · ext x
    change (∃ i, degreeIn (indexed G v e) (J i) x = 3) ↔ x = v.symm z
    constructor
    · rintro ⟨i,hi⟩
      rw [degree] at hi
      split at hi
      · exact v.eq_symm_apply.mpr (by tauto)
      · contradiction
    · rintro rfl
      exact ⟨0,by simp [degree]⟩

end TriangleTransfer.SimpleEncoding
#print axioms TriangleTransfer.SimpleEncoding.coloring
#print axioms TriangleTransfer.SimpleEncoding.bridgeless
#print axioms TriangleTransfer.SimpleEncoding.positive_of_no_four
#print axioms TriangleTransfer.SimpleEncoding.of_one_defect
