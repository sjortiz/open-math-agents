import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Tactic

open SimpleGraph
namespace DyadicDetour

/-- A cyclic successor computed by an ordinary increment, wrapping at the last index. -/
def next {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val+1 < n then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

theorem val_next {n : ℕ} (i : Fin n) :
    (next i).val = if i.val+1<n then i.val+1 else 0 := by
  unfold next
  split <;> simp_all

theorem cycle_cases {n : ℕ} {i j : Fin n} (h : (cycleGraph n).Adj i j) :
    next i = j ∨ next j = i := by
  rw [cycleGraph_adj'] at h
  simp only [Fin.ext_iff, val_next]
  rcases h with h|h <;> by_cases e : i < j
  · rw [Fin.coe_sub_iff_lt.mpr e] at h
    split_ifs <;> omega
  · rw [Fin.sub_val_of_le (le_of_not_gt e)] at h
    split_ifs <;> omega
  · rw [Fin.sub_val_of_le e.le] at h
    split_ifs <;> omega
  · by_cases el : j < i
    · rw [Fin.coe_sub_iff_lt.mpr el] at h
      split_ifs <;> omega
    · have eq := le_antisymm (le_of_not_gt el) (le_of_not_gt e)
      rw [eq, Fin.sub_val_of_le le_rfl] at h
      omega

theorem from_next {V : Type*} {G : SimpleGraph V} {n : ℕ} (f : Fin n → V)
    (hf : Function.Injective f) (h : ∀ i, G.Adj (f i) (f (next i))) :
    cycleGraph n ⊑ G := by
  refine ⟨⟨⟨f,?_⟩,hf⟩⟩
  intro i j hij
  rcases cycle_cases hij with rfl | he
  · exact h i
  · rw [← he]
    exact (h j).symm

private def idx {n t : ℕ} (ht : t ≤ n) (j : Fin (n+t)) : Fin n :=
  if h : j.val < 2*t then ⟨j.val/2,by omega⟩ else ⟨j.val-t,by omega⟩

private def extra {n t : ℕ} (j : Fin (n+t)) := j.val < 2*t ∧ j.val%2=1

private instance {n t : ℕ} (j : Fin (n+t)) : Decidable (extra j) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem val_idx {n t : ℕ} (ht : t ≤ n) (j : Fin (n+t)) :
    (idx ht j).val = if j.val < 2*t then j.val/2 else j.val-t := by
  unfold idx
  split <;> simp_all

/-- Subdivide any number of consecutive edges using mutually distinct private detours. -/
theorem interpolate {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (base detour : Fin n → V) (hb : Function.Injective base) (hd : Function.Injective detour)
    (sep : ∀ i j, base i ≠ detour j)
    (hbase : ∀ i, G.Adj (base i) (base (next i)))
    (hdet : ∀ i, G.Adj (base i) (detour i) ∧ G.Adj (detour i) (base (next i)))
    {t : ℕ} (ht : t ≤ n) : cycleGraph (n+t) ⊑ G := by
  let f := fun j : Fin (n+t) => if extra j then detour (idx ht j) else base (idx ht j)
  apply from_next f
  · intro i j he
    unfold f at he
    by_cases hi : extra i <;> by_cases hj : extra j <;> simp [hi,hj] at he
    · have h := congrArg Fin.val (hd he)
      simp only [val_idx] at h
      unfold extra at hi hj
      apply Fin.ext
      split_ifs at h <;> omega
    · exact False.elim (sep _ _ he.symm)
    · exact False.elim (sep _ _ he)
    · have h := congrArg Fin.val (hb he)
      simp only [val_idx] at h
      unfold extra at hi hj
      apply Fin.ext
      split_ifs at h <;> omega
  · intro j
    have hj := val_next j
    have hix := val_idx ht j
    have hnx := val_idx ht (next j)
    by_cases h : extra j
    · have hs : ¬ extra (next j) := by
        unfold extra at *
        split_ifs at hj <;> omega
      have hi : idx ht (next j) = next (idx ht j) := by
        apply Fin.ext
        rw [val_next]
        unfold extra at h
        split_ifs at * <;> omega
      simpa only [f, if_pos h, if_neg hs, hi] using (hdet (idx ht j)).2
    · by_cases hs : extra (next j)
      · have hi : idx ht (next j) = idx ht j := by
          apply Fin.ext
          unfold extra at *
          split_ifs at * <;> omega
        simpa only [f, if_neg h, if_pos hs, hi] using (hdet (idx ht j)).1
      · have hi : idx ht (next j) = next (idx ht j) := by
          apply Fin.ext
          rw [val_next]
          unfold extra at *
          split_ifs at * <;> omega
        simpa only [f, if_neg h, if_neg hs, hi] using hbase (idx ht j)

end DyadicDetour
