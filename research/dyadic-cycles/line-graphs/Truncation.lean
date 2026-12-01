import Spectrum

open SimpleGraph Finset
namespace DyadicDetour
variable {V : Type*} (G : SimpleGraph V)

/-- Replace every vertex by the clique of its incident darts, joining opposite darts. -/
def truncation : SimpleGraph G.Dart where
  Adj x y := (x.fst = y.fst ∧ x ≠ y) ∨ x.symm = y
  symm := ⟨by
    rintro x y (⟨h,e⟩|rfl)
    · exact Or.inl ⟨h.symm,e.symm⟩
    · exact Or.inr x.symm_symm⟩
  loopless := ⟨fun x => by simp [Dart.symm_ne]⟩

private theorem clique_blocks {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hf : Function.Injective f) (hs : ∀ i, G.Adj (f i) (f (next i)))
    (cnt : ℕ → ℕ) (other : ∀ i : Fin n, Fin (cnt i.val) ↪ V)
    (ha : ∀ i j, G.Adj (f i) (other i j))
    (sep : ∀ i j, other i j ≠ f (prev i) ∧ other i j ≠ f (next i)) :
    cycleGraph (blockSum (fun j => cnt j + 2) n) ⊑ truncation G := by
  let dst (i : Fin n) : Fin (cnt i.val + 2) → V :=
    Fin.cases (f (prev i)) (Fin.lastCases (f (next i)) (other i))
  have pn (i : Fin n) : f (prev i) ≠ f (next i) := by
    intro e
    exact next_next_ne hn i (by rw [← hf e,next_prev])
  have adj (i : Fin n) (u : Fin (cnt i.val+2)) : G.Adj (f i) (dst i u) := by
    refine Fin.cases ?_ (Fin.lastCases ?_ (fun j => ?_)) u
    · simpa [dst,next_prev] using (hs (prev i)).symm
    · simpa only [dst,Fin.cases_succ,Fin.lastCases_last] using hs i
    · simpa [dst] using ha i j
  have inj (i : Fin n) : Function.Injective (dst i) := by
    have first : ∀ x : Fin (cnt i.val+1), f (prev i) ≠ Fin.lastCases (f (next i)) (other i) x := by
      refine Fin.lastCases ?_ (fun j => ?_)
      · simpa using pn i
      · simpa using (sep i j).1.symm
    have last : Function.Injective (Fin.lastCases (f (next i)) (other i)) := by
      intro x
      refine Fin.lastCases ?_ ?_ x
      · intro y
        refine Fin.lastCases (fun _ => rfl) (fun j eq => ?_) y
        exact ((sep i j).2 (by simpa using eq.symm)).elim
      · intro j y
        refine Fin.lastCases (fun eq => ?_) (fun k eq => ?_) y
        · exact ((sep i j).2 (by simpa using eq)).elim
        · exact congrArg Fin.castSucc ((other i).injective (by simpa using eq))
    intro x
    refine Fin.cases ?_ ?_ x
    · intro y
      refine Fin.cases (fun _ => rfl) (fun j eq => (first j eq).elim) y
    · intro j y
      refine Fin.cases (fun eq => (first j eq.symm).elim) (fun k eq => congrArg Fin.succ (last eq)) y
  let dart (p : (i : Fin n) × Fin (cnt i.val+2)) : G.Dart := ⟨(f p.1,dst p.1 p.2),adj _ _⟩
  have di : Function.Injective dart := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    have h : i = j := hf (congrArg (fun d : G.Dart => d.fst) e)
    subst j
    exact congrArg (Sigma.mk i) (inj i (congrArg (fun d : G.Dart => d.snd) e))
  refine block_cycle (fun j => cnt j+2) (fun _ => by omega) dart di ?_ ?_
  · intro i u hu
    refine Or.inl ⟨rfl,fun he => ?_⟩
    have := congrArg (fun p : (j : Fin n) × Fin (cnt j.val+2) => p.2.val) (di he)
    change u = u+1 at this
    omega
  · intro i
    apply Or.inr
    apply Dart.ext
    apply Prod.ext
    · change dst i ⟨_,_⟩ = f (next i)
      have h : (⟨cnt i.val+2-1,by omega⟩ : Fin (cnt i.val+2)) =
          (Fin.last (cnt i.val)).succ := Fin.ext (by simp)
      rw [h]
      simp only [dst,Fin.cases_succ,Fin.lastCases_last]
    · change f i = dst (next i) 0
      simp [dst,prev_next]

theorem truncation_spectrum {n : ℕ} [Fintype V] [DecidableRel G.Adj] (hn : 3 ≤ n)
    (f : Fin n → V) (hf : Function.Injective f) (hs : ∀ i, G.Adj (f i) (f (next i)))
    {t : ℕ} (ht : t ≤ ∑ i, (G.degree (f i) - 2)) : cycleGraph (2*n+t) ⊑ truncation G := by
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
  let cnt j := min (cap j) (t-blockSum cap j)
  have le (i : Fin n) : cnt i.val ≤ (outside i).card := by
    rw [← hc']
    exact min_le_left _ _
  let enum (i : Fin n) := (Fintype.equivFinOfCardEq (Fintype.card_coe (outside i))).symm
  let other (i : Fin n) : Fin (cnt i.val) ↪ V :=
    ((Fin.castLEEmb (le i)).trans (enum i).toEmbedding).trans (Function.Embedding.subtype _)
  have mem (i : Fin n) (j) : other i j ∈ outside i := (enum i (Fin.castLE (le i) j)).property
  have h := clique_blocks G hn f hf hs cnt other (fun i j =>
      (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (mem i j)).1) (by
    intro i j
    simpa using (Finset.mem_sdiff.mp (mem i j)).2)
  have take (m : ℕ) : blockSum (fun j => cnt j+2) m = 2*m + min t (blockSum cap m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [blockSum_succ,blockSum_succ,ih]
      dsimp [cnt]
      omega
  rwa [take,total,Nat.min_eq_left ht] at h

end DyadicDetour
#print axioms DyadicDetour.truncation_spectrum
