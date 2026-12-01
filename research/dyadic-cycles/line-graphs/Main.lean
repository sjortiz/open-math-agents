import Line

open SimpleGraph
namespace DyadicDetour
variable {V : Type*} (G : SimpleGraph V)

def prev {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val = 0 then ⟨n-1,by omega⟩ else ⟨i.val-1,by omega⟩
private theorem next_inj {n : ℕ} : Function.Injective (@next n) := by
  intro i j he
  have h := congrArg Fin.val he
  simp only [val_next] at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem prev_next {n : ℕ} (i : Fin n) : prev (next i) = i := by
  apply Fin.ext
  have hn := val_next i
  unfold prev
  split <;> simp only <;> split_ifs at hn <;> omega

theorem next_next_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : next (next i) ≠ i := by
  intro h
  have h₁ := val_next i
  have h₂ := val_next (next i)
  rw [h] at h₂
  split_ifs at * <;> omega

private theorem outside [Fintype V] [DecidableRel G.Adj] (hdeg : ∀ v, 3 ≤ G.degree v)
    {n : ℕ} (f : Fin n → V)
    (hc : ∀ i j, G.Adj (f i) (f j) → next i = j ∨ next j = i) (i : Fin n) :
    ∃ z, G.Adj (f i) z ∧ ∀ j, z ≠ f j := by
  classical
  by_contra! h
  have sub : G.neighborFinset (f i) ⊆ {f (next i),f (prev i)} := by
    intro y hy
    have ha := (G.mem_neighborFinset _ _).mp hy
    obtain ⟨j,rfl⟩ := h y ha
    rcases hc i j ha with he | he
    · simp [he]
    · have e : prev i = j := he ▸ prev_next j
      simp [e]
  have nbd := Finset.card_le_card sub
  have small : ({f (next i), f (prev i)} : Finset V).card ≤ 2 :=
    Finset.card_le_two
  rw [card_neighborFinset_eq_degree] at nbd
  have := hdeg (f i)
  omega

/-- Line graph of a finite graph of minimum degree three contains cycles throughout
a dyadic interval from the length of a shortest base cycle. -/
theorem line_interval [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (deg : ∀ v, 3 ≤ G.degree v) :
    ∃ n, 3 ≤ n ∧ ∀ t ≤ n, cycleGraph (n+t) ⊑ G.lineGraph := by
  classical
  obtain ⟨n,hn,f,hf,hs,hc⟩ := induced_ring G (fun v => le_trans (by decide : 2 ≤ 3) (deg v))
  choose z hz hout using outside G deg f hc
  let b (i : Fin n) : G.edgeSet := ⟨s(f i, f (next i)),hs i⟩
  let d (i : Fin n) : G.edgeSet := ⟨s(f (next i), z (next i)),hz (next i)⟩
  have hb : Function.Injective b := by
    intro i j he
    have he' := congrArg Subtype.val he
    change s(f i,f (next i)) = s(f j,f (next j)) at he'
    rcases Sym2.eq_iff.mp he' with ⟨h,_⟩ | ⟨h,h'⟩
    · exact hf h
    · have e := hf h
      have e' := hf h'
      exact (next_next_ne hn i (by rw [e',← e])).elim
  have hd : Function.Injective d := by
    intro i j he
    have he' := congrArg Subtype.val he
    change s(f (next i),z (next i)) = s(f (next j),z (next j)) at he'
    rcases Sym2.eq_iff.mp he' with ⟨h,_⟩ | ⟨h,_⟩
    · exact next_inj (hf h)
    · exact (hout _ _ h.symm).elim
  have sep (i j) : b i ≠ d j := by
    intro he
    have he' := congrArg Subtype.val he
    change s(f i,f (next i)) = s(f (next j),z (next j)) at he'
    rcases Sym2.eq_iff.mp he' with ⟨_,h⟩ | ⟨h,_⟩ <;> exact hout _ _ h.symm
  refine ⟨n,hn,fun t ht => interpolate b d hb hd sep (fun i => ?_) (fun i => ?_) ht⟩
  · apply lineGraph_adj_iff_exists.mpr
    refine ⟨fun h => (hs i).ne (congrArg f (hb h)), f (next i), ?_, ?_⟩ <;> simp [b]
  · constructor
    · exact lineGraph_adj_iff_exists.mpr ⟨sep _ _, f (next i), by simp [b], by simp [d]⟩
    · exact lineGraph_adj_iff_exists.mpr ⟨(sep _ _).symm, f (next i), by simp [d], by simp [b]⟩

theorem erdos64_lineGraph [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (deg : ∀ v, 3 ≤ G.degree v) :
    ∃ (k : ℕ) (v : G.edgeSet) (c : G.lineGraph.Walk v v),
      k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k := by
  obtain ⟨n,hn,h⟩ := line_interval G deg
  let k := Nat.log 2 n + 1
  have lo : n < 2^k := Nat.lt_pow_succ_log_self (by decide) n
  have hlog := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hi : 2^k ≤ n+n := by
    dsimp [k]
    rw [pow_succ]
    omega
  have hk : 2 ≤ k := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^1 ≤ n by omega)
    omega
  have hc := h (2^k-n) (by omega)
  rw [show n+(2^k-n) = 2^k by omega] at hc
  obtain ⟨v,c,hc,hsize⟩ := (cycleGraph_isContained_iff (by omega : 2 < 2^k)).mp hc
  exact ⟨k,v,c,hk,hc,hsize⟩

end DyadicDetour
#print axioms DyadicDetour.erdos64_lineGraph
