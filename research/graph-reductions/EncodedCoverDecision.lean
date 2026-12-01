import CliqueCoverEncoding

/-! Decision semantics for undirected edge lists with arbitrary natural vertex labels. -/

namespace CliqueCoverEncoding

open CliqueCoverSubdivision Finset

/-- A finite vertex cover of the emitted undirected edges within the encoded budget. -/
def Accepts (out : List OutputEdge × ℕ) : Prop :=
  ∃ S : Finset Label, S.card ≤ out.2 ∧ ∀ e ∈ out.1, e.1 ∈ S ∨ e.2 ∈ S

variable (vs : Finset ℕ) (es : List Edge)
variable (bounds : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs)

private theorem realize_edge {z : OutputEdge} (h : z ∈ expand es) :
    ∃ x y : Point (↥vs) (InputEdge es),
      label vs es x = z.1 ∧ label vs es y = z.2 ∧ (decodedGraph vs es bounds).Adj x y := by
  obtain ⟨e,he,hz⟩ := List.mem_flatMap.mp h
  let i : InputEdge es := ⟨e,List.mem_toFinset.mpr he⟩
  simp only [segments,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · refine ⟨.inl (left vs es bounds i),.inr (.inl i),rfl,rfl,?_⟩
    exact Or.inl h
  · refine ⟨.inr (.inl i),.inr (.inr i),rfl,rfl,?_⟩
    exact Or.inl h
  · refine ⟨.inr (.inr i),.inl (right vs es bounds i),rfl,rfl,?_⟩
    exact Or.inl h

theorem accepts_iff_transversal (hne : ∀ e ∈ es, e.1 ≠ e.2) (b : ℕ) :
    Accepts (encode (es,b)) ↔
      (decodedGraph vs es bounds).cliqueTransversalNumber ≤ (encode (es,b)).2 := by
  classical
  let G := decodedGraph vs es bounds
  have eq : G = graph (left vs es bounds) (right vs es bounds) :=
    SimpleGraph.ext (funext fun x => funext fun y => propext (listed_iff_adj vs es bounds x y))
  have free : G.CliqueFree 3 := eq ▸ triangle_free _ _ (fun e h =>
    hne e.val (List.mem_toFinset.mp e.property) (congrArg Subtype.val h))
  let f : Point (↥vs) (InputEdge es) ↪ Label := ⟨label vs es,label_injective vs es⟩
  change Accepts (encode (es,b)) ↔ G.cliqueTransversalNumber ≤ _
  rw [transversal_le_iff]
  constructor
  · rintro ⟨S,hs,cover⟩
    let T := Finset.univ.filter (fun x => f x ∈ S)
    have mem (x) : x ∈ T ↔ f x ∈ S := by simp [T]
    have sub : T.map f ⊆ S := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
      exact (mem x).mp hx
    refine ⟨T,(transversal_iff_vertexCover free T).mpr ?_,?_⟩
    · intro x y h
      change (f x,f y) ∈ expand es ∨ (f y,f x) ∈ expand es at h
      rw [Finset.mem_coe,Finset.mem_coe,mem,mem]
      exact h.elim (fun h => cover _ h) (fun h => (cover _ h).symm)
    · have bound := card_le_card sub
      simpa using bound.trans hs
  · rintro ⟨T,ht,hs⟩
    refine ⟨T.map f,by simpa using hs,?_⟩
    intro e he
    obtain ⟨x,y,hx,hy,hadj⟩ := realize_edge vs es bounds he
    have h := ((transversal_iff_vertexCover free T).mp ht) hadj
    rcases h with h|h
    · exact Or.inl (Finset.mem_map.mpr ⟨x,h,hx⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨y,h,hy⟩)

#print axioms accepts_iff_transversal
end CliqueCoverEncoding
