import FormalConjectures.ErdosProblems.«151»
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Independent extensions of a neighborhood in the maximal-clique transversal problem. -/
namespace CliqueExtensions
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- The lone neighbors of x are its neighbors across edges in no triangle. -/
noncomputable def lone (x : Fin n) : Finset (Fin n) :=
  univ.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)

/-- Vertices outside the closed neighborhood of x which can be added individually.
Two adjacent common neighbors of x and y form a diamond with x and y. -/
noncomputable def available (x : Fin n) : Finset (Fin n) :=
  univ.filter (fun y => x ≠ y ∧ ¬ G.Adj x y ∧
    (∀ a, G.Adj x a → y ∉ lone G a) ∧
    G.IsIndepSet ((G.neighborFinset x ∩ G.neighborFinset y : Finset _) : Set _))

theorem extend_neighborhood (x : Fin n) (Y : Finset (Fin n))
    (hY : Y ⊆ available G x) (ind : G.IsIndepSet Y) :
    G.cliqueTransversalNumber ≤ n - (G.degree x + Y.card) := by
  classical
  let N := G.neighborFinset x
  have hN (a) : a ∈ N ↔ G.Adj x a := G.mem_neighborFinset _ _
  have dis : Disjoint N Y := Finset.disjoint_left.mpr (fun a ha hy =>
    (mem_filter.mp (hY hy)).2.2.1 ((hN a).mp ha))
  have cover : G.IsCliqueTransversal (N ∪ Y)ᶜ := by
    intro K hK
    by_contra! fail
    have inside {k} (hk : k ∈ K) : k ∈ N ∨ k ∈ Y :=
      mem_union.mp (notMem_compl.mp (fail k hk))
    have extend (z : Fin n) (hz : ∀ k ∈ K, G.Adj z k) : False := by
      have cl : G.IsClique (insert z K : Finset _) := by
        rw [coe_insert,isClique_insert]
        exact ⟨hK.1.1, fun k hk _ => hz k hk⟩
      have inz := hK.1.le_of_ge cl (subset_insert z K) (mem_insert_self _ _)
      exact G.irrefl (hz z inz)
    by_cases hy : ∃ y ∈ K, y ∈ Y
    · obtain ⟨y,hyK,hyY⟩ := hy
      have prop := (mem_filter.mp (hY hyY)).2
      have rest (a) (ha : a ∈ K) (ne : a ≠ y) : a ∈ N ∧ G.Adj y a := by
        refine ⟨(inside ha).resolve_right (fun haY =>
          ind haY hyY ne (hK.1.1 ha hyK ne)), hK.1.1 hyK ha ne.symm⟩
      obtain ⟨a,ha,ne⟩ := exists_mem_ne hK.2 y
      obtain ⟨haN,hya⟩ := rest a ha ne
      have only (k) (hk : k ∈ K) : k = y ∨ k = a := by
        by_contra! other
        obtain ⟨hkN,hyk⟩ := rest k hk other.1
        have ak := hK.1.1 hk ha other.2
        exact prop.2.2.2 (mem_inter.mpr ⟨hkN, (G.mem_neighborFinset _ _).mpr hyk⟩)
          (mem_inter.mpr ⟨haN, (G.mem_neighborFinset _ _).mpr hya⟩) other.2 ak
      have edge : ∃ z, G.Adj a z ∧ G.Adj y z := by
        by_contra no
        exact prop.2.2.1 a ((hN _).mp haN) (mem_filter.mpr ⟨mem_univ _,hya.symm,no⟩)
      obtain ⟨z,haz,hyz⟩ := edge
      exact extend z (fun k hk => (only k hk).elim (fun e => e ▸ hyz.symm) (fun e => e ▸ haz.symm))
    · exact extend x (fun k hk => (hN k).mp ((inside hk).resolve_right (fun h => hy ⟨k,hk,h⟩)))
  have ht : G.cliqueTransversalNumber ≤ (N ∪ Y)ᶜ.card := Nat.sInf_le ⟨_,cover,rfl⟩
  simpa only [card_compl,Fintype.card_fin,card_union_of_disjoint dis,N,card_neighborFinset_eq_degree] using ht

#print axioms extend_neighborhood
/-- Each side is an edge in the link of x. -/
noncomputable def sides (x : Fin n) : Finset (Finset (Fin n)) :=
  ((G.neighborFinset x).powersetCard 2).filter (fun S => G.IsClique S)

/-- Vertices other than x completing a side to a triangle. -/
noncomputable def pages (x : Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (fun y => y ≠ x ∧ ∀ a ∈ S, G.Adj y a)

theorem capacity (x : Fin n) :
    n ≤ 1 + G.degree x + (available G x).card +
      (∑ a ∈ G.neighborFinset x, ((lone G a).erase x).card) +
      ∑ S ∈ sides G x, (pages G x S).card := by
  classical
  let N := G.neighborFinset x
  let L := N.biUnion (fun a => (lone G a).erase x)
  let P := (sides G x).biUnion (pages G x)
  have sub : univ ⊆ insert x N ∪ available G x ∪ L ∪ P := by
    intro y _
    by_cases eq : y = x
    · simp [eq]
    by_cases adj : G.Adj x y
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr adj))))
    by_cases lonebad : ∃ a, G.Adj x a ∧ y ∈ lone G a
    · obtain ⟨a,ha,hy⟩ := lonebad
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨a,(G.mem_neighborFinset _ _).mpr ha,mem_erase.mpr ⟨eq,hy⟩⟩))
    have hcross : ∀ a, G.Adj x a → y ∉ lone G a := fun a ha hy => lonebad ⟨a,ha,hy⟩
    by_cases ind : G.IsIndepSet ((G.neighborFinset x ∩ G.neighborFinset y : Finset _) : Set _)
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,Ne.symm eq,adj,hcross,ind⟩)))
    simp only [SimpleGraph.IsIndepSet,Set.Pairwise] at ind
    push Not at ind
    obtain ⟨a,ha,b,hb,ne,hab⟩ := ind
    have ha' := mem_inter.mp ha
    have hb' := mem_inter.mp hb
    apply mem_union_right _ (mem_biUnion.mpr ⟨{a,b},?_,?_⟩)
    · apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨insert_subset ha'.1 (singleton_subset_iff.mpr hb'.1),card_pair ne⟩,?_⟩
      simpa using (show a ≠ b → G.Adj a b from fun _ => hab)
    · apply mem_filter.mpr
      refine ⟨mem_univ _,eq,?_⟩
      intro v hv
      rcases (by simpa using hv : v = a ∨ v = b) with rfl|rfl
      · exact (G.mem_neighborFinset _ _).mp ha'.2
      · exact (G.mem_neighborFinset _ _).mp hb'.2
  have h := card_le_card sub
  have b1 := card_insert_le x N
  have b2 := card_union_le (insert x N) (available G x)
  have b3 := card_union_le (insert x N ∪ available G x) L
  have b4 := card_union_le (insert x N ∪ available G x ∪ L) P
  have bl := card_biUnion_le (s := N) (t := fun a => (lone G a).erase x)
  have bp := card_biUnion_le (s := sides G x) (t := pages G x)
  change L.card ≤ _ at bl
  change P.card ≤ _ at bp
  change L.card ≤ ∑ a ∈ G.neighborFinset x, ((lone G a).erase x).card at bl
  have hx : N.card = G.degree x := G.card_neighborFinset_eq_degree _
  rw [card_univ,Fintype.card_fin] at h
  omega

theorem degree_twelve_capacity (x : Fin n) (deg : G.degree x = 12)
    (hn : 13 ≤ n) (bad : n-13 < G.cliqueTransversalNumber) :
    n ≤ 13 + (∑ a ∈ G.neighborFinset x, ((lone G a).erase x).card) +
      ∑ S ∈ sides G x, (pages G x S).card := by
  have nil : available G x = ∅ := by
    by_contra h
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr h
    have := extend_neighborhood G x {y} (singleton_subset_iff.mpr hy) (by simp)
    simp only [deg,card_singleton] at this
    omega
  simpa [deg,nil] using capacity G x

#print axioms degree_twelve_capacity

end CliqueExtensions
