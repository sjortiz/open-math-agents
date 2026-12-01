import StrongFive
import ExactOneFamily

/-! Five even edge sets from a one-defect four-parity cover. -/
open SimpleGraph StarMatching BergeFulkersonConjecture
open OMA.S_opg_strong_5_cycle_double_cover_conjecture

namespace OneTriangle
private def color (S : Finset (Fin 4)) : Finset (Fin 5) :=
  if S.card = 1 then insert (Fin.last 4) (S.map Fin.castSuccEmb) else Sᶜ.map Fin.castSuccEmb

private theorem double : ∀ S : Finset (Fin 4), S.card=1 ∨ S.card=2 → (color S).card=2 := by
  decide +kernel

private def count {α} (a b c : Finset α) (i : α) [DecidableEq α] : ℕ :=
  (if i∈a then 1 else 0)+(if i∈b then 1 else 0)+(if i∈c then 1 else 0)

local instance (p : Finset (Fin 4) → Prop) [DecidablePred p] : Decidable (∀ s, p s) := Fintype.decidableForallFintype

private theorem localRule : ∀ a b c : Finset (Fin 4),
    (a.card=1 ∨ a.card=2) → (b.card=1 ∨ b.card=2) → (c.card=1 ∨ c.card=2) →
    (∀ i, count a b c i % 2 = 1) →
    (∀ i, count (color a) (color b) (color c) i % 2 = 0) ∧
    count (color a) (color b) (color c) (Fin.last 4) = (if count a b c 0=3 then 0 else
      if ∀ i, count a b c i=1 then 2 else 0) := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

private theorem triple_count {E α : Type} [DecidableEq E] [DecidableEq α]
    (a b c : E) (ab : a≠b) (ac : a≠c) (bc : b≠c) (f : E → Finset α) (i : α) :
    (({a,b,c} : Finset E).filter fun e => i∈f e).card = count (f a) (f b) (f c) i := by
  by_cases ha : i∈f a <;> by_cases hb : i∈f b <;> by_cases hc : i∈f c <;>
    simp [count,Finset.filter_insert,Finset.filter_singleton,ha,hb,hc,ab,ac,bc]

theorem five_even {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cubic : IsCubic G) {z : V} {F : Fin 4 → G.Subgraph} (h : OneDefect G z F) :
    ∃ D : Fin 5 → Finset G.edgeSet, (∀ i, IsEven Subtype.val (D i)) ∧
      (∀ e, (Finset.univ.filter fun i => e∈D i).card=2) ∧
      ∀ v, ((D (Fin.last 4)).filter fun e => v∈e.val).card = if v=z then 0 else 2 := by
  classical
  let mask (e : G.edgeSet) := Finset.univ.filter (fun i : Fin 4 => e.val∈(F i).edgeSet)
  let D (i : Fin 5) := Finset.univ.filter (fun e : G.edgeSet => i∈color (mask e))
  have size (e : G.edgeSet) : (mask e).card=1 ∨ (mask e).card=2 := h.2.2.2 e e.property
  have localDeg (v : V) : (∀ i, Even ((D i).filter fun e => v∈e.val).card) ∧
      ((D (Fin.last 4)).filter fun e => v∈e.val).card = if v=z then 0 else 2 := by
    let S := Finset.univ.filter (fun e : G.edgeSet => v∈e.val)
    have image : S.image Subtype.val = G.incidenceFinset v := by
      ext e
      simp only [S,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,G.mem_incidenceFinset]
      exact ⟨fun ⟨x,hx,eq⟩ => eq ▸ ⟨x.property,hx⟩,fun he => ⟨⟨e,he.1⟩,he.2,rfl⟩⟩
    have cardS : S.card=3 := by
      rw [←Finset.card_image_of_injective S Subtype.val_injective,image,G.card_incidenceFinset_eq_degree,cubic]
    obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Finset.card_eq_three.mp cardS
    have once (i : Fin 4) (hi : i≠0 ∨ v≠z) : count (mask a) (mask b) (mask c) i = 1 := by
      obtain ⟨y,adj,uniq⟩ := h.2.1 i v hi
      rw [←triple_count a b c ab ac bc mask i,←eq,Finset.card_eq_one_iff_existsUnique]
      let e : G.edgeSet := ⟨s(v,y),(F i).adj_sub adj⟩
      have mem : (e : Sym2 V)=s(v,y) := rfl
      refine ⟨e,by simpa [S,mask,mem] using adj,?_⟩
      intro f hf
      obtain ⟨hv,hf'⟩ := Finset.mem_filter.mp hf
      obtain ⟨w,hw⟩ := Sym2.mem_iff_exists.mp ((Finset.mem_filter.mp hv).2)
      have adj' := (Finset.mem_filter.mp hf').2
      rw [hw] at adj'
      apply Subtype.ext
      rw [hw,uniq w adj',mem]
    have special (hv : v=z) : count (mask a) (mask b) (mask c) 0 = 3 := by
      rw [←triple_count a b c ab ac bc mask 0,←eq,Finset.filter_true_of_mem]
      · exact cardS
      · intro e he
        have mem := (Finset.mem_filter.mp he).2
        obtain ⟨w,eqw⟩ := Sym2.mem_iff_exists.mp mem
        have adj := e.property
        rw [eqw] at adj
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        rw [eqw]
        subst v
        exact h.2.2.1 w adj
    have odd (i : Fin 4) : count (mask a) (mask b) (mask c) i % 2=1 := by
      by_cases hi : i≠0 ∨ v≠z
      · rw [once i hi]
      · push Not at hi
        rw [hi.1,special hi.2]
    obtain ⟨par,degree⟩ := localRule _ _ _ (size a) (size b) (size c) odd
    have cnt (i : Fin 5) : ((D i).filter fun e => v∈e.val).card =
        count (color (mask a)) (color (mask b)) (color (mask c)) i := by
      rw [←triple_count a b c ab ac bc (fun e => color (mask e)) i,←eq]
      congr 1
      ext e
      simp [D,S,and_comm]
    refine ⟨fun i => Nat.even_iff.mpr ((congrArg (· % 2) (cnt i)).trans (par i)),?_⟩
    rw [cnt,degree]
    by_cases hv : v=z
    · simp [hv,special hv]
    · simp [hv,fun i => once i (Or.inr hv)]
  refine ⟨D,fun i v => (localDeg v).1 i,?_,fun v => (localDeg v).2⟩
  intro e
  have eq : Finset.univ.filter (fun i => e∈D i) = color (mask e) := by ext; simp [D]
  rw [eq]
  exact double _ (size e)

end OneTriangle

#print axioms OneTriangle.five_even

open OneTriangle in
theorem G52Matching.residual_family_five_cycles (r : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 62+4*r ∧ G.Connected ∧ IsCubic G ∧ G.IsBridgeless ∧
      (¬ ∃ φ, StarMap G petersenGraph φ) ∧
      (¬ ∃ F : Fin 4 → G.Subgraph, (∀ i, (F i).IsPerfectMatching) ∧
        ∀ e∈G.edgeSet, ∃ i, e∈(F i).edgeSet) ∧
      ∃ (z : V) (D : Fin 5 → Finset G.edgeSet), (∀ i, IsEven Subtype.val (D i)) ∧
        (∀ e, (Finset.univ.filter fun i => e∈D i).card=2) ∧
        ∀ v, ((D (Fin.last 4)).filter fun e => v∈e.val).card = if v=z then 0 else 2 := by
  obtain ⟨V,_,_,G,_,card,conn,cubic,hb,nc,_,_,⟨z,F,h⟩,nf⟩ := residual_family_exact_one r
  exact ⟨V,_,_,G,_,card,conn,cubic,hb,nc,nf,z,five_even cubic h⟩

#print axioms G52Matching.residual_family_five_cycles
