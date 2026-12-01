import DenseClusteringCorrect

/-! The compiled clustering threshold is invariant under arbitrary orderings of the input triples. -/

namespace DenseClustering

open BalancedMeans BinaryTripleObjective IncidenceCoverGraph

private theorem index_equiv {α : Type} {a b : List α} (h : a.Perm b) :
    ∃ e : Fin a.length ≃ Fin b.length, ∀ i, a.get i = b.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | cons x h ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨(finSuccEquiv _).trans ((e.optionCongr).trans (finSuccEquiv _).symm),?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using he j
  | swap a b l =>
    refine ⟨Equiv.swap 0 (Fin.succ 0),?_⟩
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp
    · simp
    · rw [Equiv.swap_apply_of_ne_of_ne (by exact Fin.succ_ne_zero _)
        (by intro h; have z := congrArg Fin.val h; change k.val+1+1 = 0+1 at z; omega)]
      rfl
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨e,he⟩ := ih₁
    obtain ⟨f,hf⟩ := ih₂
    exact ⟨e.trans f,fun i => (he i).trans (hf (e i))⟩

private theorem points_perm {cs ds : List Column} (h : cs.Perm ds) : (points cs).Perm (points ds) :=
  (h.flatMap_right _).append ((h.map _).append (h.map _))

private theorem edges_perm {cs ds : List Column} (h : cs.Perm ds) : (edges cs).Perm (edges ds) :=
  (h.flatMap_right _).append ((h.flatMap_right _).append ((h.flatMap_right _).append (h.map _)))

private theorem lookup {cs : List Column} (i : Fin (edges cs).length) (j : Fin (points cs).length) :
    readBits (matrix cs) i j = bit ((edges cs).get i,(points cs).get j) := by
  simp [readBits,matrix,List.getD_eq_getElem?_getD,i.isLt,j.isLt]

private theorem matching_indices {α : Type} {a b : List α} {n : ℕ} (h : a.Perm b) (ha : a.length = n) :
    ∃ e : Equiv.Perm (Fin n), ∀ i,
      a.get (finCongr ha.symm i) = b.get (finCongr (h.length_eq.symm.trans ha).symm (e i)) := by
  obtain ⟨f,hf⟩ := index_equiv h
  let hb := h.length_eq.symm.trans ha
  refine ⟨(finCongr ha.symm).trans (f.trans (finCongr hb)),?_⟩
  intro i
  exact hf _

theorem bits_permute {cs ds : List Column} (h : cs.Perm ds) {d v : ℕ}
    (hedges : (edges cs).length = d) (hpoints : (points cs).length = v) :
    ∃ σ : Equiv.Perm (Fin d), ∃ π : Equiv.Perm (Fin v), ∀ i j,
      readBits (matrix cs) i j = readBits (matrix ds) (σ i) (π j) := by
  obtain ⟨σ,hs⟩ := matching_indices (edges_perm h) hedges
  obtain ⟨π,hp⟩ := matching_indices (points_perm h) hpoints
  refine ⟨σ,π,fun i j => ?_⟩
  let a := finCongr hedges.symm i
  let b := finCongr hpoints.symm j
  let c := finCongr ((edges_perm h).length_eq.symm.trans hedges).symm (σ i)
  let z := finCongr ((points_perm h).length_eq.symm.trans hpoints).symm (π j)
  calc
    _ = bit ((edges cs).get a,(points cs).get b) := lookup a b
    _ = bit ((edges ds).get c,(points ds).get z) := congrArg bit (Prod.ext (hs i) (hp j))
    _ = _ := (lookup c z).symm

private theorem energy_reindex {d k : ℕ} (a b : Fin d → Fin (k*3) → Bool)
    (σ : Equiv.Perm (Fin d)) (π : Equiv.Perm (Fin (k*3)))
    (h : ∀ i j, a i j = b (σ i) (π j)) (p : Layout k 3) :
    euclideanEnergy (realPoints a) p = euclideanEnergy (realPoints b) (p.trans π) := by
  unfold euclideanEnergy
  rw [← Equiv.sum_comp σ (fun i => energy (realPoints b i) (p.trans π))]
  apply Finset.sum_congr rfl
  intro i _
  simp only [energy,cost,means,realPoints,Equiv.trans_apply,h]

private theorem count_flat {α β : Type} (f : α → List β) {l : ℕ} (h : ∀ x, (f x).length = l)
    (xs : List α) : (xs.flatMap f).length = xs.length * l := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [h,ih,Nat.succ_mul,Nat.add_comm]

theorem table_sizes (cs : List Column) :
    (points cs).length = 5*cs.length ∧ (edges cs).length = 10*cs.length := by
  have p : (cs.flatMap fun c => three (fun i => slot i c)).length = cs.length*3 :=
    count_flat (l := 3) (fun c : Column => three (fun i => slot i c)) (fun _ => rfl) cs
  have g (i : Fin 3) : (edgeBlock i cs).length = cs.length*3 :=
    count_flat (l := 3) (fun c : Column => three (fun j => coordinate i j c)) (fun _ => rfl) cs
  simp only [points,edges,List.length_append,List.length_map,p,g]
  omega

theorem exactCover_iff_permuted_cut (q : ℕ) (rows : Fin (q*3) → Fin 3 → Fin (q*3))
    (cs : List Column) (order : (columns rows).Perm cs) (inj : ∀ c, Function.Injective (rows c))
    (reg : ∀ b, (occurrences rows b).card = 3) :
    ExactCover rows ↔ ∃ p : Layout (q*5) 3, euclideanEnergy (realPoints
      (readBits (d := q*3*3 + (q*3*3 + (q*3*3 + q*3))) (matrix cs))) p < 30*(q:ℝ)+4/3 := by
  have cn : (columns rows).length = q*3 := by simp [columns]
  obtain ⟨hp,he⟩ := table_sizes (columns rows)
  rw [cn] at hp he
  obtain ⟨σ,π,h⟩ := bits_permute order
    (show (edges (columns rows)).length = q*3*3+(q*3*3+(q*3*3+q*3)) by omega)
    (show (points (columns rows)).length = q*5*3 by omega)
  rw [exactCover_iff_compiled_cut q rows inj reg]
  constructor
  · rintro ⟨p,bound⟩
    exact ⟨p.trans π,(energy_reindex _ _ σ π h p) ▸ bound⟩
  · rintro ⟨p,bound⟩
    refine ⟨p.trans π.symm,?_⟩
    rw [energy_reindex _ _ σ π h (p.trans π.symm)]
    have inv : (p.trans π.symm).trans π = p := by ext x; simp
    rwa [inv]

#print axioms exactCover_iff_permuted_cut
end DenseClustering
