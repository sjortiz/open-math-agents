import A5Graph
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases

/-! At most four pairs of heavy rows can meet outside the nineteen inside points. -/
namespace PlaneTen.A5
open Finset
open scoped Classical

def heavyAt (A : Supports) (p : Interior) := univ.filter fun a : Fin 6 => p ∈ A (.inl a)
def presentPairs (A : Supports) :=
  univ.biUnion fun p : Interior => (heavyAt A p).powersetCard 2
def omittedPairs (A : Supports) := (univ : Finset (Fin 6)).powersetCard 2 \ presentPairs A

theorem four_missing_pairs {A : Supports} (hA : InteriorDesign A) :
    (omittedPairs A).card ≤ 4 := by
  have mass : (∑ p : Interior, (heavyAt A p).card) = 30 := by
    calc
      _ = ∑ p : Interior, ∑ a : Fin 6, (if p ∈ A (.inl a) then 1 else 0 : ℕ) := by
        apply sum_congr rfl; intro p _; rw [← sum_filter]; simp [heavyAt]
      _ = ∑ a : Fin 6, (A (.inl a)).card := by
        rw [sum_comm]; simp
      _ = 30 := by simp [hA.1]
  have linear (p q : Interior) (ne : p ≠ q) :
      Disjoint ((heavyAt A p).powersetCard 2) ((heavyAt A q).powersetCard 2) := by
    apply disjoint_left.mpr
    intro e hp hq
    obtain ⟨ep,ec⟩ := mem_powersetCard.mp hp
    have eq := (mem_powersetCard.mp hq).1
    obtain ⟨a,ha,b,hb,ane⟩ := one_lt_card.mp (show 1 < e.card by omega)
    obtain ⟨_,_,uniq⟩ := hA.2.2 p q ne
    have hit (r : Fin 6) (hr : r ∈ e) :
        p ∈ A (.inl r) ∧ q ∈ A (.inl r) := ⟨(mem_filter.mp (ep hr)).2,(mem_filter.mp (eq hr)).2⟩
    exact ane (Sum.inl.inj ((uniq _ (hit a ha)).trans (uniq _ (hit b hb)).symm))
  have count : (presentPairs A).card = ∑ p : Interior, ((heavyAt A p).powersetCard 2).card :=
    card_biUnion (fun p _ q _ ne => linear p q ne)
  have point (p : Interior) : (heavyAt A p).card ≤ 1 + ((heavyAt A p).powersetCard 2).card := by
    rw [card_powersetCard]
    have cap : (heavyAt A p).card ≤ 6 := card_le_univ _
    generalize (heavyAt A p).card = c at cap ⊢
    interval_cases c <;> decide
  have lb := sum_le_sum (s := (univ : Finset Interior)) (fun p _ => point p)
  rw [sum_add_distrib,←count,mass] at lb
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at lb
  have sub : presentPairs A ⊆ (univ : Finset (Fin 6)).powersetCard 2 := by
    intro e he
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp he
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hx).2⟩
  rw [omittedPairs,card_sdiff_of_subset sub,card_powersetCard,card_univ,Fintype.card_fin]
  change 15 - (presentPairs A).card ≤ 4
  omega

#print axioms four_missing_pairs
private abbrev labels (B : Finset Row) := univ.filter fun a : Fin 6 => Sum.inl a ∈ B

theorem block_census {A : Supports} {blocks : Finset (Finset Row)}
    (inside : InteriorDesign A) (part : ExteriorPartition A blocks) :
    let t := (blocks.filter fun B => heavy B = 2).card
    let u := (blocks.filter fun B => heavy B = 1).card
    let v := (blocks.filter fun B => heavy B = 0).card
    t ≤ 4 ∧ 2*t + u = 36 ∧ v = 56+t := by
  dsimp only
  obtain ⟨size,grade,_,shape,clq,unique⟩ := part
  let T := blocks.filter fun B => heavy B = 2
  have memLabels (B : Finset Row) (a : Fin 6) : a ∈ labels B ↔ Sum.inl a ∈ B := by simp [labels]
  have image : T.image labels ⊆ omittedPairs A := by
    intro F hf
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hf
    obtain ⟨hb,two⟩ := mem_filter.mp hB
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,two⟩,?_⟩
    intro h
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp h
    have sub := (mem_powersetCard.mp hp).1
    obtain ⟨a,ha,b,hb',ne⟩ := one_lt_card.mp (show 1 < (labels B).card by change 1 < heavy B; omega)
    have dis := clq B hb _ ((memLabels _ _).mp ha) _ ((memLabels _ _).mp hb')
      (fun eq => ne (Sum.inl.inj eq))
    exact disjoint_left.mp dis (mem_filter.mp (sub ha)).2 (mem_filter.mp (sub hb')).2
  have inj : Set.InjOn labels (↑T : Set (Finset Row)) := by
    intro B hB K hK eq
    obtain ⟨hb,two⟩ := mem_filter.mp hB
    have hk := (mem_filter.mp hK).1
    obtain ⟨a,ha,b,hb',ne⟩ := one_lt_card.mp (show 1 < (labels B).card by change 1 < heavy B; omega)
    have hn : (Sum.inl a : Row) ≠ Sum.inl b := fun eq => ne (Sum.inl.inj eq)
    have haB := (memLabels _ _).mp ha
    have hbB := (memLabels _ _).mp hb'
    have dis := clq B hb _ haB _ hbB hn
    obtain ⟨_,_,only⟩ := unique _ _ hn dis
    exact (only B ⟨hb,haB,hbB⟩).trans
      (only K ⟨hk,(memLabels _ _).mp (eq ▸ ha),(memLabels _ _).mp (eq ▸ hb')⟩).symm
  have cap := card_le_card image
  rw [card_image_of_injOn inj] at cap
  have four : T.card ≤ 4 := cap.trans (four_missing_pairs inside)
  have mass : (∑ B ∈ blocks, heavy B) = 36 := by
    calc
      _ = ∑ B ∈ blocks, ∑ a : Fin 6, (if Sum.inl a ∈ B then 1 else 0 : ℕ) := by
        apply sum_congr rfl; intro B _; rw [← sum_filter]; simp [heavy]
      _ = ∑ a : Fin 6, (blocks.filter fun B => Sum.inl a ∈ B).card := by rw [sum_comm]; simp
      _ = 36 := by simp [grade]
  have weighted := sum_congr (s₁ := blocks) rfl (fun B hb =>
    show heavy B = 2 * (if heavy B = 2 then 1 else 0) + (if heavy B = 1 then 1 else 0) by
      rcases shape B hb with hh|hh|hh <;> simp [hh.1])
  have total := sum_congr (s₁ := blocks) rfl (fun B hb =>
    show (1 : ℕ) = (if heavy B = 2 then 1 else 0) + (if heavy B = 1 then 1 else 0) +
      (if heavy B = 0 then 1 else 0) by
      rcases shape B hb with hh|hh|hh <;> simp [hh.1])
  simp only [sum_add_distrib, ← mul_sum] at weighted
  simp only [sum_add_distrib] at total
  simp [mass] at weighted
  simp [size] at total
  exact ⟨four,by omega,by omega⟩

#print axioms block_census

end PlaneTen.A5
