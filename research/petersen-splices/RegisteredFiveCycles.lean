import RegisteredFamily

/-! Recover the distinguished member of a five-cycle double cover from a four-set parity cover.
This is the parity-cover formulation behind Mazzuoccolo and Mkrtchyan, Conjectures 8 and 10,
also recorded in the catalogue notes by @mattk7 and used in @vick33's cycle-cover approach. -/

namespace PetersenDefect.FiveCycles

open OMA.S_arxiv_2504_19201 TriangleTransfer.SimpleEncoding

private def weight {k : ℕ} (B : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun i => B i = true).card

/-- A singleton receives its own index and the fifth colour. A pair receives the
two complementary colours among the first four. -/
private def use (B : Fin 4 → Bool) (k : Fin 5) : Bool :=
  Fin.lastCases (decide (weight B = 1))
    (fun i => if weight B = 1 then B i else !(B i)) k

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private lemma edge_rule : ∀ B : Fin 4 → Bool, 1 ≤ weight B → weight B ≤ 2 →
    weight (use B) = 2 := by decide +kernel

private lemma vertex_rule : ∀ B : Fin 3 → Fin 4 → Bool,
    (∀ i, Odd (weight (fun a => B a i))) →
    (∀ a, 1 ≤ weight (B a) ∧ weight (B a) ≤ 2) →
    (∀ k, Even (weight (fun a => use (B a) k))) ∧
      weight (fun a => use (B a) 4) =
        (if ∃ i, weight (fun a => B a i) = 3 then 0 else 2) := by
  decide +kernel

open Classical in
private lemma count_index {m k : ℕ} (s : Set (Fin m)) (f : Fin k ≃ s) (J : Set (Fin m)) :
    (s ∩ J).ncard = weight (fun a => decide ((f a).val ∈ J)) := by
  classical
  let T : Finset (Fin k) := Finset.univ.filter (fun a => (f a).val ∈ J)
  have eq : s ∩ J = (fun a => (f a).val) '' (T : Set (Fin k)) := by
    ext x
    constructor
    · rintro ⟨hx,hJ⟩
      refine ⟨f.symm ⟨x,hx⟩,?_,by simp⟩
      simpa [T] using hJ
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(f a).property,(Finset.mem_filter.mp ha).2⟩
  have inject : Function.Injective (fun a : Fin k => (f a).val) := Subtype.val_injective.comp f.injective
  rw [eq,Set.ncard_image_of_injective _ inject,
    Set.ncard_coe_finset]
  simp [T,weight]

/-- Five even subgraphs cover every edge exactly twice. The fifth has degree zero
at the defective vertices and degree two at all other vertices. -/
theorem of_parity {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (cubic : ∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3)
    (J : Fin 4 → Set (Fin m)) (h : IsParityCover G J) :
    ∃ C : Fin 5 → Set (Fin m), (∀ k, C k ⊆ G.edgeSet) ∧
      (∀ k, ∀ v ∈ G.vertexSet, Even (degreeIn G (C k) v)) ∧
      (∀ e ∈ G.edgeSet, {k : Fin 5 | e ∈ C k}.ncard = 2) ∧
      ∀ v ∈ G.vertexSet, (degreeIn G (C 4) v = 0 ↔ ∃ i, degreeIn G (J i) v = 3) ∧
        (degreeIn G (C 4) v = 2 ↔ ¬ ∃ i, degreeIn G (J i) v = 3) := by
  classical
  let B (d : Fin m) (i : Fin 4) := decide (d ∈ J i)
  let C (k : Fin 5) := {d | d ∈ G.edgeSet ∧ use (B d) k = true}
  have weights (d : Fin m) (hd : d ∈ G.edgeSet) : 1 ≤ weight (B d) ∧ weight (B d) ≤ 2 := by
    obtain ⟨⟨i,hi⟩,bound⟩ := h.2.2 d hd
    have eq : {i : Fin 4 | d ∈ J i} = ↑(Finset.univ.filter fun i => B d i = true) := by
      ext i; simp [B]
    rw [eq,Set.ncard_coe_finset] at bound
    refine ⟨Finset.card_pos.mpr ⟨i,?_⟩,bound⟩
    simp [B,hi]
  have star (v : Fin n) (hv : v ∈ G.vertexSet) :
      (∀ k, Even (degreeIn G (C k) v)) ∧
      degreeIn G (C 4) v = (if ∃ i, degreeIn G (J i) v = 3 then 0 else 2) := by
    let e : Fin 3 ≃ G.incidenceSet v := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,←cubic v hv,Set.ncard_eq_toFinset_card',Set.toFinset_card])
    let A (a : Fin 3) := B (e a).val
    have dJ (i : Fin 4) : degreeIn G (J i) v = weight (fun a => A a i) :=
      count_index (G.incidenceSet v) e (J i)
    have de (a : Fin 3) := G.incidenceSet_subset_edgeSet v (e a).property
    have dC (k : Fin 5) : degreeIn G (C k) v = weight (fun a => use (A a) k) := by
      unfold degreeIn
      rw [count_index _ e]
      congr 1
      funext a
      simp [C,A,de a]
    obtain ⟨ev,number⟩ := vertex_rule A (fun i => dJ i ▸ h.2.1 i v hv)
      (fun a => weights _ (de a))
    exact ⟨fun k => dC k ▸ ev k,by simpa only [dC,dJ] using number⟩
  refine ⟨C,fun _ _ h => h.1,fun k v hv => (star v hv).1 k,?_,?_⟩
  · intro d hd
    have eq : {k : Fin 5 | d ∈ C k} = ↑(Finset.univ.filter fun k => use (B d) k = true) := by
      ext i; simp [C,hd]
    rw [eq,Set.ncard_coe_finset]
    exact edge_rule _ (weights d hd).1 (weights d hd).2
  · intro v hv
    rw [(star v hv).2]
    split <;> simp_all

/-- The same family has a five-cycle double cover with one member missing exactly one vertex. -/
theorem family (r : ℕ) :
    ∃ (m : ℕ) (G : Graph (Fin (62+4*r)) (Fin m)), G.vertexSet = Set.univ ∧
      (∀ j x, ¬ G.IsLoopAt j x) ∧ (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) ∧
      Bridgeless G ∧
      (¬ ∃ (φ : Fin m → Fin 15) (c : Fin (62+4*r) → Fin 10), ∀ x ∈ G.vertexSet,
        φ '' G.incidenceSet x = ↑(PetersenSplice.petersenStar (c x)) ∧ Set.InjOn φ (G.incidenceSet x)) ∧
      (¬ ∃ J : Fin 4 → Set (Fin m), (∀ i, J i ⊆ G.edgeSet) ∧
        (∀ i, ∀ x ∈ G.vertexSet, degreeIn G (J i) x = 1) ∧ ∀ j ∈ G.edgeSet, ∃ i, j ∈ J i) ∧
      ∃ (C : Fin 5 → Set (Fin m)) (z : Fin (62+4*r)),
        (∀ k, C k ⊆ G.edgeSet) ∧ (∀ k, ∀ v ∈ G.vertexSet, Even (degreeIn G (C k) v)) ∧
        (∀ d ∈ G.edgeSet, {k : Fin 5 | d ∈ C k}.ncard = 2) ∧
        ∀ x, degreeIn G (C 4) x = (if x=z then 0 else 2) := by
  classical
  obtain ⟨m,G,univ,loop,cubic,bridge,noColor,noFour,_,J,hJ,count⟩ :=
    PetersenDefect.registered_family_exactly_one r
  obtain ⟨z,single⟩ := Set.ncard_eq_one.mp count
  obtain ⟨C,sub,ev,cov,dist⟩ := of_parity G cubic J hJ
  refine ⟨m,G,univ,loop,cubic,bridge,noColor,noFour,C,z,sub,ev,cov,?_⟩
  intro x
  have atX := dist x (univ ▸ Set.mem_univ _)
  have iff : (∃ i, degreeIn G (J i) x = 3) ↔ x = z := by
    change x ∈ {x | ∃ i, degreeIn G (J i) x = 3} ↔ _
    rw [single,Set.mem_singleton_iff]
  split_ifs with eq
  · exact atX.1.mpr (iff.mpr eq)
  · exact atX.2.mpr (eq ∘ iff.mp)

end PetersenDefect.FiveCycles
#print axioms PetersenDefect.FiveCycles.of_parity
#print axioms PetersenDefect.FiveCycles.family
