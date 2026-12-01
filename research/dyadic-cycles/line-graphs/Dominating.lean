import Trail
open SimpleGraph Finset
namespace DyadicDetour
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The edges incident to at least one vertex of a given ring, including chords. -/
noncomputable def touched [Finite V] {n : ℕ} (f : Fin n → V) : Finset G.edgeSet := by
  classical
  letI := Fintype.ofFinite V
  exact Finset.univ.filter (fun e : G.edgeSet => ∃ i, f i ∈ e.val)

theorem mem_touched [Finite V] {n : ℕ} (f : Fin n → V) (e : G.edgeSet) :
    e ∈ touched f ↔ ∃ i, f i ∈ e.val := by
  classical
  simp [touched]

/-- Every length from the size of a closed trail through the number of edges it
touches occurs in its line graph, and in every graph containing its line graph. -/
theorem closed_trail_spectrum [Finite V] {n L : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (base : Fin n ↪ G.edgeSet)
    (hi : ∀ i, f i ∈ (base i).val) (ho : ∀ i, f i ∈ (base (next i)).val)
    (hline : G.lineGraph ⊑ H) (hlo : n ≤ L) (hhi : L ≤ (touched (G:=G) f).card) :
    cycleGraph L ⊑ H := by
  classical
  let C := Finset.univ.map base
  have sub : C ⊆ touched f := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    exact (mem_touched _ _).mpr ⟨_, hi i⟩
  let A := touched f \ C
  have card : A.card = (touched (G:=G) f).card - n := by
    simp [A, Finset.card_sdiff_of_subset sub, C]
  have le : L-n ≤ A.card := by omega
  let enum := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let extra : Fin (L-n) ↪ G.edgeSet :=
    ((Fin.castLEEmb le).trans enum.toEmbedding).trans (Function.Embedding.subtype _)
  have mem (j) : extra j ∈ A := (enum (Fin.castLE le j)).property
  have lift := trail_insert G hn f base hi ho extra (by
    intro i j eq
    apply (Finset.mem_sdiff.mp (mem j)).2
    rw [←eq]
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩) (by
    intro j
    exact (mem_touched _ _).mp (Finset.mem_sdiff.mp (mem j)).1)
  rw [show n+(L-n) = L by omega] at lift
  exact lift.trans hline

/-- A closed trail meeting sufficiently many edges certifies the Erdős–Gyárfás
conclusion in every ambient graph containing its line graph. -/
theorem erdos64_of_closed_trail [Finite V] {n k : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (base : Fin n ↪ G.edgeSet)
    (hi : ∀ i, f i ∈ (base i).val) (ho : ∀ i, f i ∈ (base (next i)).val)
    (hline : G.lineGraph ⊑ H) (hlo : n ≤ 2^k) (hhi : 2^k ≤ (touched (G:=G) f).card) :
    ∃ (k : ℕ) (v : W) (c : H.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k := by
  obtain ⟨v,c,hc,hlen⟩ := (cycleGraph_isContained_iff (by omega : 2 < 2^k)).mp
    (closed_trail_spectrum hn f base hi ho hline hlo hhi)
  refine ⟨k,v,c,?_,hc,hlen⟩
  by_contra! h
  interval_cases k <;> norm_num at hlo <;> omega

end DyadicDetour
#print axioms DyadicDetour.closed_trail_spectrum
#print axioms DyadicDetour.erdos64_of_closed_trail
