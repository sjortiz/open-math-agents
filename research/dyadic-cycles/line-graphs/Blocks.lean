import Main
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open SimpleGraph Finset
namespace DyadicDetour

def blockSum (W : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range j, W i
@[simp] theorem blockSum_zero (W : ℕ → ℕ) : blockSum W 0 = 0 := by simp [blockSum]
@[simp] theorem blockSum_succ (W : ℕ → ℕ) (j : ℕ) : blockSum W (j+1) = blockSum W j + W j :=
  Finset.sum_range_succ W j

theorem blockSum_mono (W : ℕ → ℕ) : Monotone (blockSum W) :=
  monotone_nat_of_le_succ (by intro j; simp)
private theorem unique_block (W : ℕ → ℕ) {i j a b : ℕ} (ha : a < W i) (hb : b < W j)
    (he : blockSum W i + a = blockSum W j + b) : i = j ∧ a = b := by
  wlog e : i ≤ j generalizing i j a b
  · exact (this hb ha he.symm (by omega)).imp Eq.symm Eq.symm
  by_cases eq : i=j
  · subst j
    omega
  · have h := blockSum_mono W (show i+1 ≤ j by omega)
    rw [blockSum_succ] at h
    omega

private theorem exists_block (W : ℕ → ℕ) (n k : ℕ) (h : k < blockSum W n) :
    ∃ i < n, ∃ a < W i, k = blockSum W i + a := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [blockSum_succ] at h
    by_cases hn : k < blockSum W n
    · obtain ⟨i,hi,a,ha,he⟩ := ih hn
      exact ⟨i,by omega,a,ha,he⟩
    · exact ⟨n,by omega,k-blockSum W n,by omega,by omega⟩

private def blockIndex {n : ℕ} (W : ℕ → ℕ) (p : (i : Fin n) × Fin (W i.val)) : Fin (blockSum W n) :=
  ⟨blockSum W p.1.val+p.2.val,by
    have h := blockSum_mono W (show p.1.val+1 ≤ n by omega)
    rw [blockSum_succ] at h
    omega⟩

private theorem block_bij {n : ℕ} (W : ℕ → ℕ) : Function.Bijective (@blockIndex n W) := by
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ he
    have h := unique_block W a.isLt b.isLt (congrArg Fin.val he)
    have e : i = j := Fin.ext h.1
    subst j
    exact congrArg (Sigma.mk i) (Fin.ext h.2)
  · rintro ⟨k,hk⟩
    obtain ⟨i,hi,a,ha,he⟩ := exists_block W n k hk
    exact ⟨⟨⟨i,hi⟩,⟨a,ha⟩⟩, Fin.ext he.symm⟩

private noncomputable def bix {n : ℕ} (W : ℕ → ℕ) :
    ((i : Fin n) × Fin (W i.val)) ≃ Fin (blockSum W n) := Equiv.ofBijective _ (block_bij W)

theorem block_cycle {V : Type*} {G : SimpleGraph V} {n : ℕ} (W : ℕ → ℕ)
    (pos : ∀ i : Fin n, 0 < W i.val) (v : ((i : Fin n) × Fin (W i.val)) → V)
    (inj : Function.Injective v)
    (internal : ∀ (i : Fin n) (u : ℕ) (hu : u+1 < W i.val),
      G.Adj (v ⟨i,⟨u,by omega⟩⟩) (v ⟨i,⟨u+1,hu⟩⟩))
    (bridge : ∀ i : Fin n, G.Adj (v ⟨i,⟨W i.val-1,by have := pos i; omega⟩⟩)
      (v ⟨next i,⟨0,pos _⟩⟩)) :
    cycleGraph (blockSum W n) ⊑ G := by
  let e := @bix n W
  apply from_next (fun x => v (e.symm x)) (inj.comp e.symm.injective)
  intro x
  obtain ⟨⟨i,u⟩,rfl⟩ := e.surjective x
  simp only [Equiv.symm_apply_apply]
  have hx := val_next (e ⟨i,u⟩)
  change (next (e ⟨i,u⟩)).val =
    if blockSum W i.val+u.val+1 < blockSum W n then blockSum W i.val+u.val+1 else 0 at hx
  have hle := blockSum_mono W (show i.val+1 ≤ n by omega)
  rw [blockSum_succ] at hle
  by_cases h : u.val+1 < W i.val
  · have he : next (e ⟨i,u⟩) = e ⟨i,⟨u.val+1,h⟩⟩ := by
      apply Fin.ext
      change _ = blockSum W i.val+(u.val+1)
      split_ifs at hx <;> omega
    rw [he,Equiv.symm_apply_apply]
    exact internal i u.val h
  · have he : next (e ⟨i,u⟩) = e ⟨next i,⟨0,pos _⟩⟩ := by
      apply Fin.ext
      change _ = blockSum W (next i).val + 0
      have hi := val_next i
      by_cases last : i.val+1<n
      · rw [if_pos last] at hi
        rw [hi,blockSum_succ]
        have hlt := blockSum_mono W (show i.val+1+1 ≤ n by omega)
        rw [blockSum_succ,blockSum_succ] at hlt
        have := pos ⟨i.val+1,last⟩
        change 0 < W (i.val+1) at this
        split_ifs at hx <;> omega
      · rw [if_neg last] at hi
        rw [hi,blockSum_zero]
        have endeq : n = i.val+1 := by omega
        have hend : blockSum W n = blockSum W i.val + W i.val := (congrArg (blockSum W) endeq).trans (blockSum_succ _ _)
        split_ifs at hx <;> omega
    rw [he,Equiv.symm_apply_apply]
    have eu : u = (⟨W i.val-1,by have := pos i; omega⟩ : Fin (W i.val)) := Fin.ext (by change u.val = W i.val-1; omega)
    rw [eu]
    exact bridge i

end DyadicDetour
#print axioms DyadicDetour.block_cycle
