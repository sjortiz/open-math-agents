import FormalConjectures.ErdosProblems.«151»
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic

/-! Clique transversals after replacing every edge with a path of length three. -/

namespace CliqueCoverSubdivision

open SimpleGraph Finset

variable {V E : Type*}

/-- In a triangle-free graph every edge is a maximal clique. -/
theorem edge_maximal {G : SimpleGraph V} (hfree : G.CliqueFree 3) {a b : V}
    (hab : G.Adj a b) [DecidableEq V] : G.IsBigMaximalClique {a,b} := by
  refine ⟨⟨?_, ?_⟩, by simp [hab.ne]⟩
  · simpa using (G.isClique_pair.mpr fun _ => hab)
  · intro s hs hsub v hv
    by_contra hn
    have va : v ≠ a := fun eq => hn (by simp [eq])
    have vb : v ≠ b := fun eq => hn (by simp [eq])
    have ha : a ∈ s := hsub (by simp)
    have hb : b ∈ s := hsub (by simp)
    exact hfree {v,a,b} (is3Clique_triple_iff.mpr ⟨hs hv ha va, hs hv hb vb, hab⟩)

/-- Hitting the nontrivial maximal cliques is precisely covering all edges on this family. -/
theorem transversal_iff_vertexCover {G : SimpleGraph V} (hfree : G.CliqueFree 3)
    (T : Finset V) : G.IsCliqueTransversal T ↔ G.IsVertexCover (T : Set V) := by
  classical
  constructor
  · intro hit a b hab
    obtain ⟨v, hv, hT⟩ := hit _ (edge_maximal hfree hab)
    rcases Finset.mem_insert.mp hv with h|h
    · exact Or.inl (h ▸ hT)
    · exact Or.inr (Finset.mem_singleton.mp h ▸ hT)
  · intro cover s hs
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hs.2
    rcases cover (hs.1.1 ha hb hne) with hx | hx
    · exact ⟨a, ha, hx⟩
    · exact ⟨b, hb, hx⟩

theorem transversal_le_iff {G : SimpleGraph V} [Fintype V] (n : ℕ) :
    G.cliqueTransversalNumber ≤ n ↔ ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card ≤ n := by
  classical
  have full : G.IsCliqueTransversal Finset.univ := by
    intro s hs
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hs.2
    exact ⟨a, ha, Finset.mem_univ _⟩
  have nonempty : Set.Nonempty {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k} :=
    ⟨_, _, full, rfl⟩
  constructor
  · intro hn
    obtain ⟨T, hT, hcard⟩ := Nat.sInf_mem nonempty
    exact ⟨T, hT, hcard.le.trans hn⟩
  · rintro ⟨T, hT, hn⟩
    exact (Nat.sInf_le (show ∃ s : Finset V, G.IsCliqueTransversal s ∧ s.card = T.card from
      ⟨T, hT, rfl⟩)).trans hn

abbrev Point (V E : Type*) := V ⊕ (E ⊕ E)

variable (left right : E → V)

def adjacent : Point V E → Point V E → Prop
  | .inl v, .inr (.inl e) | .inr (.inl e), .inl v => v = left e
  | .inl v, .inr (.inr e) | .inr (.inr e), .inl v => v = right e
  | .inr (.inl e), .inr (.inr f) | .inr (.inr f), .inr (.inl e) => e = f
  | _, _ => False

def graph : SimpleGraph (Point V E) where
  Adj := adjacent left right
  symm := ⟨by rintro (a|a|a) (b|b|b) <;> simp [adjacent]⟩
  loopless := ⟨by rintro (a|a|a) <;> simp [adjacent]⟩

instance [DecidableEq E] [DecidableEq V] : DecidableRel (graph left right).Adj := by
  rintro (a|a|a) (b|b|b) <;> dsimp [graph, adjacent] <;> infer_instance

theorem triangle_free (hne : ∀ e, left e ≠ right e) : (graph left right).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a,b,c,hab,hbc,hca,_⟩ := is3Clique_iff.mp hs
  rcases a with a|a|a <;> rcases b with b|b|b <;> rcases c with c|c|c <;>
    simp only [graph, adjacent] at hab hbc hca <;> grind

/-- A cover on the subdivision has three local conditions per original edge. -/
private theorem cover_split (T : Finset (Point V E)) :
    (graph left right).IsVertexCover (T : Set (Point V E)) ↔
      (∀ e, left e ∈ T.toLeft ∨ e ∈ T.toRight.toLeft) ∧
      (∀ e, e ∈ T.toRight.toLeft ∨ e ∈ T.toRight.toRight) ∧
      (∀ e, right e ∈ T.toLeft ∨ e ∈ T.toRight.toRight) := by
  simp only [Finset.mem_toLeft, Finset.mem_toRight]
  change (∀ ⦃a b⦄, adjacent left right a b → a ∈ T ∨ b ∈ T) ↔ _
  constructor
  · intro h
    exact ⟨fun e => @h (.inl (left e)) (.inr (.inl e)) rfl,
      fun e => @h (.inr (.inl e)) (.inr (.inr e)) rfl,
      fun e => @h (.inl (right e)) (.inr (.inr e)) rfl⟩
  · rintro ⟨h₁,h₂,h₃⟩ (v|v|v) (w|w|w) hadj <;>
      simp only [adjacent] at hadj <;> grind

/-- Each subdivided edge costs exactly one extra vertex at the optimum. -/
theorem cover_subdivision_iff [Fintype E] (b : ℕ) :
    (∃ A : Finset V, (∀ e, left e ∈ A ∨ right e ∈ A) ∧ A.card ≤ b) ↔
    ∃ T : Finset (Point V E), (graph left right).IsVertexCover (T : Set _) ∧
      T.card ≤ b + Fintype.card E := by
  classical
  constructor
  · rintro ⟨A, hA, hb⟩
    let L := Finset.univ.filter fun e => left e ∉ A
    let T := A.disjSum (L.disjSum Lᶜ)
    refine ⟨T, (cover_split left right _).mpr ?_, ?_⟩
    · simp only [T, Finset.toLeft_disjSum, Finset.toRight_disjSum, L,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_not]
      exact ⟨fun e => em _, fun e => (em _).symm, fun e => (hA e).symm⟩
    · have h := Finset.card_le_univ L
      simp only [T, Finset.card_disjSum, Finset.card_compl]
      omega
  · rintro ⟨T, hcover, hb⟩
    let A := T.toLeft
    let L := T.toRight.toLeft
    let R := T.toRight.toRight
    let bad := Finset.univ.filter (fun e => left e ∉ A ∧ right e ∉ A)
    obtain ⟨hleft, hmid, hright⟩ := (cover_split left right T).mp hcover
    have both : bad ⊆ L ∩ R := by
      intro e he
      have he' : left e ∉ A ∧ right e ∉ A := (Finset.mem_filter.mp he).2
      exact Finset.mem_inter.mpr ⟨(hleft e).resolve_left he'.1, (hright e).resolve_left he'.2⟩
    have allEdges : L ∪ R = Finset.univ :=
      Finset.eq_univ_of_forall fun e => Finset.mem_union.mpr (hmid e)
    have edgeCount := Finset.card_union_add_card_inter L R
    rw [allEdges, Finset.card_univ] at edgeCount
    refine ⟨A ∪ bad.image left, ?_, ?_⟩
    · intro e
      by_cases hl : left e ∈ A
      · exact Or.inl (Finset.mem_union_left _ hl)
      by_cases hr : right e ∈ A
      · exact Or.inr (Finset.mem_union_left _ hr)
      have he : e ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hr⟩
      exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem left he))
    · have hA : A.card + T.toRight.card = T.card := Finset.card_toLeft_add_card_toRight
      have hLR : L.card + R.card = T.toRight.card := Finset.card_toLeft_add_card_toRight
      have i := Finset.card_le_card both
      have u := Finset.card_union_le A (bad.image left)
      have : (bad.image left).card ≤ bad.card := Finset.card_image_le
      omega

/-- Exact threshold transfer into the graph invariant in Erdős 151. -/
theorem clique_threshold_iff [Fintype V] [Fintype E] (hne : ∀ e, left e ≠ right e) (b : ℕ) :
    (graph left right).cliqueTransversalNumber ≤ b + Fintype.card E ↔
    ∃ A : Finset V, (∀ e, left e ∈ A ∨ right e ∈ A) ∧ A.card ≤ b := by
  rw [transversal_le_iff, cover_subdivision_iff]
  exact exists_congr fun T => and_congr_left fun _ =>
    transversal_iff_vertexCover (triangle_free left right hne) T

#print axioms triangle_free
#print axioms cover_subdivision_iff
#print axioms clique_threshold_iff

end CliqueCoverSubdivision
