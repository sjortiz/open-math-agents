import Blocks
import Mathlib.Combinatorics.SimpleGraph.Girth

open SimpleGraph Finset
namespace DyadicDetour
variable {V : Type*} (G : SimpleGraph V)

theorem next_prev {n : ℕ} (i : Fin n) : next (prev i) = i := by
  apply Fin.ext
  rw [val_next]
  unfold prev
  split <;> simp only <;> split_ifs <;> omega

private theorem line_blocks {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hf : Function.Injective f) (hs : ∀ i, G.Adj (f i) (f (next i)))
    (cnt : ℕ → ℕ) (spoke : ∀ i : Fin n, Fin (cnt i.val) ↪ V)
    (ha : ∀ i j, G.Adj (f i) (spoke i j))
    (sep : ∀ i j v, spoke i j ≠ f v) :
    cycleGraph (blockSum (fun j => cnt j + 1) n) ⊑ G.lineGraph := by
  classical
  let dest (i : Fin n) : Fin (cnt i.val+1) → V := Fin.cases (f (prev i)) (spoke i)
  have adj (i : Fin n) (j : Fin (cnt i.val+1)) : G.Adj (f i) (dest i j) := by
    refine Fin.cases ?_ (fun u => ha i u) j
    simpa [dest,next_prev] using (hs (prev i)).symm
  have only (i : Fin n) (j : Fin (cnt i.val+1)) (v : Fin n) (e : dest i j = f v) :
      prev i = v := by
    revert e
    refine Fin.cases (fun eq => hf eq) (fun u eq => (sep i u v eq).elim) j
  have inj (i : Fin n) : Function.Injective (dest i) := by
    intro x
    refine Fin.cases ?_ ?_ x
    · intro y
      refine Fin.cases (fun _ => rfl) (fun v h => (sep i v _ h.symm).elim) y
    · intro u y
      refine Fin.cases (fun h => (sep i u _ h).elim) (fun v h =>
        congrArg Fin.succ ((spoke i).injective h)) y
  let e (p : (i : Fin n) × Fin (cnt i.val+1)) : G.edgeSet :=
    ⟨s(f p.1,dest p.1 p.2),adj _ _⟩
  have ei : Function.Injective e := by
    rintro ⟨i,u⟩ ⟨j,v⟩ eq
    have h := congrArg Subtype.val eq
    change s(f i,dest i u) = s(f j,dest j v) at h
    rcases Sym2.eq_iff.mp h with ⟨a,b⟩ | ⟨a,b⟩
    · have h' := hf a
      subst j
      exact congrArg (Sigma.mk i) (inj i b)
    · have h₁ := only j v i a.symm
      have h₂ := only i u j b
      have x : next i = j := by rw [← h₁,next_prev]
      have y : next j = i := by rw [← h₂,next_prev]
      exact (next_next_ne hn i (by rw [x,y])).elim
  refine block_cycle (fun j => cnt j+1) (fun _ => by omega) e ei ?_ ?_
  · intro i u hu
    apply lineGraph_adj_iff_exists.mpr
    refine ⟨fun eq => ?_, f i, by simp [e], by simp [e]⟩
    have h := ei eq
    have hv := congrArg (fun p : (j : Fin n) × Fin (cnt j.val+1) => p.2.val) h
    change u = u+1 at hv
    omega
  · intro i
    apply lineGraph_adj_iff_exists.mpr
    refine ⟨fun eq => (hs i).ne (congrArg f (congrArg Sigma.fst (ei eq))), f i, by simp [e], ?_⟩
    simp [e,dest,prev_next]

private def takeCount (cap : ℕ → ℕ) (t j : ℕ) := min (cap j) (t - blockSum cap j)

private theorem total_take (cap : ℕ → ℕ) (t n : ℕ) :
    blockSum (fun j => takeCount cap t j + 1) n = n + min t (blockSum cap n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [blockSum_succ,blockSum_succ,ih]
    unfold takeCount
    omega

/-- Along an induced base cycle every independent selection of outside
incidences can be inserted into the line-graph cycle. -/
theorem line_spectrum {n : ℕ} [Fintype V] [DecidableRel G.Adj] (hn : 3 ≤ n)
    (f : Fin n → V) (hf : Function.Injective f) (hs : ∀ i, G.Adj (f i) (f (next i)))
    (hc : ∀ i j, G.Adj (f i) (f j) → next i = j ∨ next j = i)
    {t : ℕ} (ht : t ≤ ∑ i, (G.degree (f i) - 2)) : cycleGraph (n+t) ⊑ G.lineGraph := by
  classical
  let outside (i : Fin n) : Finset V := G.neighborFinset (f i) \ {f (prev i),f (next i)}
  have pn (i : Fin n) : f (prev i) ≠ f (next i) := by
    intro eq
    exact next_next_ne hn i (by rw [← hf eq,next_prev])
  have card (i) : (outside i).card = G.degree (f i) - 2 := by
    have sub : {f (prev i),f (next i)} ⊆ G.neighborFinset (f i) := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rw [G.mem_neighborFinset]
      rcases hx with rfl|rfl
      · simpa only [next_prev] using (hs (prev i)).symm
      · exact hs i
    simp [outside,Finset.card_sdiff_of_subset sub,pn,card_neighborFinset_eq_degree]
  let cap := fun j => if h : j < n then (outside ⟨j,h⟩).card else 0
  have hc' (i : Fin n) : cap i.val = (outside i).card := by simp [cap,i.isLt]
  have total : blockSum cap n = ∑ i, (G.degree (f i) - 2) := by
    rw [blockSum,← Fin.sum_univ_eq_sum_range]
    simp only [hc',card]
  let cnt := takeCount cap t
  have le (i : Fin n) : cnt i.val ≤ (outside i).card := by
    rw [← hc']
    exact min_le_left _ _
  let enum (i : Fin n) := (Fintype.equivFinOfCardEq (Fintype.card_coe (outside i))).symm
  let spoke (i : Fin n) : Fin (cnt i.val) ↪ V :=
    ((Fin.castLEEmb (le i)).trans (enum i).toEmbedding).trans (Function.Embedding.subtype _)
  have mem (i : Fin n) (j) : spoke i j ∈ outside i := (enum i (Fin.castLE (le i) j)).property
  have h := line_blocks G hn f hf hs cnt spoke (fun i j =>
      (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (mem i j)).1) (by
    intro i j v eq
    have hm := Finset.mem_sdiff.mp (mem i j)
    have h' : G.Adj (f i) (f v) := eq ▸ (G.mem_neighborFinset _ _).mp hm.1
    rcases hc i v h' with e|e
    · exact hm.2 (by simp [eq,e])
    · have he : prev i = v := e ▸ prev_next v
      exact hm.2 (by simp [eq,he]))
  rwa [total_take, total, Nat.min_eq_left ht] at h

end DyadicDetour
#print axioms DyadicDetour.line_spectrum
