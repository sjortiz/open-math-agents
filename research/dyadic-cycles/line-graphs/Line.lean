import Detours
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open SimpleGraph
namespace DyadicDetour
variable {V : Type*} (G : SimpleGraph V)

set_option maxHeartbeats 2000000 in
private theorem cyclic [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (h : ∀ v, 2 ≤ G.degree v) : ¬ G.IsAcyclic := by
  classical
  intro ha
  let v := Classical.arbitrary V
  let C := G.connectedComponentMk v
  let a : C := ⟨v,rfl⟩
  let : DecidableRel C.toSimpleGraph.Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
  have deg (u : C) : C.toSimpleGraph.degree u = G.degree u.val :=
    degree_induce_of_neighborSet_subset (fun _ hu => C.mem_supp_of_adj_mem_supp u.property hu)
  obtain ⟨u,hu⟩ := (C.toSimpleGraph.degree_pos_iff_exists_adj a).mp (by
    rw [deg]
    exact lt_of_lt_of_le (by decide : 0 < 2) (h _))
  have : Nontrivial C := ⟨⟨a,u,hu.ne⟩⟩
  obtain ⟨w,hw⟩ := (ha.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  rw [deg] at hw
  have := h w.val
  omega

theorem next_adj {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : (cycleGraph n).Adj i (next i) := by
  apply cycleGraph_adj'.mpr
  have hi := val_next i
  by_cases e : i.val + 1 < n
  · right
    rw [if_pos e] at hi
    rw [Fin.sub_val_of_le (show i ≤ next i by change i.val ≤ (next i).val; omega)]
    omega
  · right
    rw [if_neg e] at hi
    rw [Fin.coe_sub_iff_lt.mpr (show next i < i by change (next i).val < i.val; omega)]
    omega

private def RingOf (n : ℕ) := 3 ≤ n ∧ ∃ f : Fin n → V,
  Function.Injective f ∧ ∀ i, G.Adj (f i) (f (next i))

private theorem segment {n : ℕ} (f : Fin n → V) (hf : Function.Injective f)
    (hstep : ∀ i, G.Adj (f i) (f (next i))) {a b : Fin n}
    (hab : a.val+1 < b.val) (ch : G.Adj (f a) (f b)) : RingOf G (b.val-a.val+1) := by
  let inc := fun j : Fin (b.val-a.val+1) => (⟨a.val+j.val,by omega⟩ : Fin n)
  refine ⟨by omega, fun j => f (inc j), fun i j he => ?_, fun j => ?_⟩
  · have he' := congrArg Fin.val (hf he)
    apply Fin.ext
    change a.val+i.val = a.val+j.val at he'
    omega
  · change G.Adj (f (inc j)) (f (inc (next j)))
    have h := val_next j
    by_cases e : j.val+1 < b.val-a.val+1
    · rw [if_pos e] at h
      have he : inc (next j) = next (inc j) := by
        apply Fin.ext
        rw [val_next]
        change a.val + (next j).val = if a.val+j.val+1<n then a.val+j.val+1 else 0
        split_ifs <;> omega
      rw [he]
      exact hstep _
    · rw [if_neg e] at h
      have h₁ : inc j = b := Fin.ext (by change a.val+j.val = b.val; omega)
      have h₂ : inc (next j) = a := Fin.ext (by change a.val+(next j).val = a.val; omega)
      rw [h₁,h₂]
      exact ch.symm

/-- A shortest simple cycle is induced, in cyclic coordinates. -/
theorem induced_ring [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (h : ∀ v, 2 ≤ G.degree v) :
    ∃ n, 3 ≤ n ∧ ∃ f : Fin n → V, Function.Injective f ∧
      (∀ i, G.Adj (f i) (f (next i))) ∧ ∀ i j, G.Adj (f i) (f j) → next i = j ∨ next j = i := by
  classical
  have hc : ∃ n, RingOf G n := by
    have ha := cyclic G h
    unfold IsAcyclic at ha
    push Not at ha
    obtain ⟨v,w,hw⟩ := ha
    obtain ⟨c⟩ := (cycleGraph_isContained_iff hw.three_le_length).mpr ⟨v,w,hw,rfl⟩
    exact ⟨w.length,hw.three_le_length,c,c.injective,fun i => c.toHom.map_rel (next_adj hw.three_le_length i)⟩
  let n := Nat.find hc
  obtain ⟨hn,f,hf,hs⟩ := Nat.find_spec hc
  refine ⟨n,hn,f,hf,hs,?_⟩
  have oriented (i j : Fin n) (e : i < j) (a : G.Adj (f i) (f j)) :
      next i = j ∨ next j = i := by
    by_contra! hh
    have h₁ := val_next i
    have h₂ := val_next j
    have hij : i.val < j.val := e
    have hi : (next i).val ≠ j.val := fun he => hh.1 (Fin.ext he)
    have hj : (next j).val ≠ i.val := fun he => hh.2 (Fin.ext he)
    have hs' := segment G f hf hs (show i.val+1<j.val by split_ifs at h₁ <;> omega) a
    exact Nat.find_min hc (show j.val-i.val+1<n by split_ifs at h₂ <;> omega) hs'
  intro i j a
  rcases lt_trichotomy i j with e|rfl|e
  · exact oriented i j e a
  · exact (a.ne rfl).elim
  · exact (oriented j i e a.symm).symm

end DyadicDetour
