import TotalTripleReduction

/-! Interpret the total compiler as an exact reduction to the registered maximal-clique objective. -/

namespace CliqueCoverEncoding

open SimpleGraph Finset CliqueCoverSubdivision TripleConflictEncoding

def vertices {α : Type*} [DecidableEq α] (es : List (α × α)) : Finset α :=
  (es.flatMap fun p => [p.1,p.2]).toFinset

private theorem mem_vertices {α : Type*} [DecidableEq α] (es : List (α × α)) (x : α) :
    x ∈ vertices es ↔ ∃ e ∈ es, x = e.1 ∨ x = e.2 := by
  simp only [vertices,List.mem_toFinset,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]

def rawGraph (es : List OutputEdge) : SimpleGraph ↥(vertices es) :=
  SimpleGraph.fromRel (fun x y => (x.val,y.val) ∈ es)

noncomputable def cliqueAccepts (out : List OutputEdge × ℕ) : Prop :=
  (rawGraph out.1).cliqueTransversalNumber ≤ out.2

private theorem raw_accepts_iff {es : List OutputEdge} (b : ℕ)
    (nl : ∀ e ∈ es, e.1 ≠ e.2) (free : (rawGraph es).CliqueFree 3) :
    cliqueAccepts (es,b) ↔ Accepts (es,b) := by
  classical
  unfold cliqueAccepts
  rw [transversal_le_iff]
  let f : (↥(vertices es)) ↪ Label := Function.Embedding.subtype _
  constructor
  · rintro ⟨T,ht,hb⟩
    refine ⟨T.map f,by simpa using hb,?_⟩
    intro e he
    let a : ↥(vertices es) := ⟨e.1,(mem_vertices _ _).mpr ⟨e,he,Or.inl rfl⟩⟩
    let z : ↥(vertices es) := ⟨e.2,(mem_vertices _ _).mpr ⟨e,he,Or.inr rfl⟩⟩
    have adj : (rawGraph es).Adj a z := ⟨fun h => nl _ he (congrArg Subtype.val h),Or.inl he⟩
    rcases ((transversal_iff_vertexCover free T).mp ht) adj with h|h
    · exact Or.inl (Finset.mem_map.mpr ⟨a,h,rfl⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨z,h,rfl⟩)
  · rintro ⟨S,hs,cover⟩
    let T := Finset.univ.filter (fun x : ↥(vertices es) => x.val ∈ S)
    have ht (x) : x ∈ T ↔ x.val ∈ S := by simp [T]
    have sub : T.map f ⊆ S := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
      exact (ht x).mp hx
    refine ⟨T,(transversal_iff_vertexCover free T).mpr ?_,?_⟩
    · intro a z adj
      change _ ≠ _ ∧ ((a.val,z.val) ∈ es ∨ (z.val,a.val) ∈ es) at adj
      rw [Finset.mem_coe,Finset.mem_coe,ht,ht]
      exact adj.2.elim (fun h => cover _ h) (fun h => (cover _ h).symm)
    · simpa using (card_le_card sub).trans hs

theorem expand_loopless (es : List Edge) : ∀ p ∈ expand es, p.1 ≠ p.2 := by
  intro p hp
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hp
  simp only [segments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl <;> simp [original,near,far]

theorem endpointBounds (es : List Edge) (e : Edge) (he : e ∈ es) :
    e.1 ∈ vertices es ∧ e.2 ∈ vertices es :=
  ⟨(mem_vertices _ _).mpr ⟨e,he,Or.inl rfl⟩,(mem_vertices _ _).mpr ⟨e,he,Or.inr rfl⟩⟩

theorem raw_subdivision_copy (es : List Edge) :
    rawGraph (expand es) ⊑ graph (left (vertices es) es (endpointBounds es))
      (right (vertices es) es (endpointBounds es)) := by
  classical
  let vs := vertices es
  let bounded := endpointBounds es
  have rep (a : ↥(vertices (expand es))) : ∃ x : Point (↥vs) (InputEdge es), label vs es x = a.val := by
    obtain ⟨e,he,h⟩ := (mem_vertices _ _).mp a.property
    obtain ⟨x,y,hx,hy,_⟩ := realize_edge vs es bounded he
    exact h.elim (fun hl => ⟨x,hx.trans hl.symm⟩) (fun hr => ⟨y,hy.trans hr.symm⟩)
  let take (a : ↥(vertices (expand es))) := Classical.choose (rep a)
  have back (a) : label vs es (take a) = a.val := Classical.choose_spec (rep a)
  refine ⟨⟨⟨take,?_⟩,?_⟩⟩
  · intro a b h
    apply (listed_iff_adj vs es bounded _ _).mp
    rw [back,back]
    exact h.2
  · intro a b h
    exact Subtype.ext ((back a).symm.trans ((congrArg (label vs es) h).trans (back b)))

theorem raw_expand_triangle_free (es : List Edge) (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    (rawGraph (expand es)).CliqueFree 3 :=
  CliqueFree.comap (raw_subdivision_copy es) (triangle_free _ _ (fun a h =>
    hne a.val (List.mem_toFinset.mp a.property) (congrArg Subtype.val h)))

private theorem conflict_loopless (cs : List Column) : ∀ e ∈ conflicts cs, e.1 ≠ e.2 := by
  intro e he
  obtain ⟨_,_,_,_,_,_,hlt,_⟩ := (mem_conflicts cs _ _).mp he
  exact hlt.ne

private theorem reject_free : (rawGraph reject.1).CliqueFree 3 := by
  apply SimpleGraph.cliqueFree_of_card_lt
  change Fintype.card ↥(vertices [(original 0,original 1)]) < 3
  rw [Fintype.card_coe]
  decide

/-- The clique-transversal number computed on the concrete graph with the emitted labels
decides exactly the input language, including malformed inputs. -/
theorem total_clique_correct (input : List Column × ℕ) :
    (rawGraph (totalCompile input).1).CliqueFree 3 ∧
      (cliqueAccepts (totalCompile input) ↔ HasExactCover input) := by
  let P (z : List OutputEdge × ℕ) := (rawGraph z.1).CliqueFree 3 ∧ ∀ p ∈ z.1, p.1 ≠ p.2
  have property : P (totalCompile input) := by
    by_cases hv : valid input = true
    · have eq : totalCompile input = compile input := if_pos hv
      apply Eq.mpr (congrArg P eq)
      exact ⟨raw_expand_triangle_free (conflicts input.1) (conflict_loopless input.1),
        expand_loopless (conflicts input.1)⟩
    · have eq : totalCompile input = reject := if_neg hv
      apply Eq.mpr (congrArg P eq)
      refine ⟨reject_free,?_⟩
      intro p hp
      have hp' : p = (original 0,original 1) := by simpa [reject] using hp
      subst p
      decide
  have eq := raw_accepts_iff (es := (totalCompile input).1) (totalCompile input).2 property.2 property.1
  exact ⟨property.1,eq.trans (total_correct input)⟩

theorem clique_solver_transfer (d : List OutputEdge × ℕ → Bool) (hd : ComplexityTheory.IsPolyTime d)
    (spec : ∀ z, (rawGraph z.1).CliqueFree 3 → (d z = true ↔ cliqueAccepts z)) :
    ∃ f : List Column × ℕ → Bool, ComplexityTheory.IsPolyTime f ∧ ∀ x, f x = true ↔ HasExactCover x :=
  ⟨fun x => d (totalCompile x),PolyTimeSqrtH4Proof.isPolyTime_comp total_time hd,fun x =>
    (spec _ (total_clique_correct x).1).trans (total_clique_correct x).2⟩

#print axioms raw_expand_triangle_free
#print axioms total_clique_correct
#print axioms clique_solver_transfer
end CliqueCoverEncoding
