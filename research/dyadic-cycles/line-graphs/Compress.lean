import WalkSpectrum
open SimpleGraph
namespace DyadicDetour
variable {V : Type*} {G : SimpleGraph V}

/-- Compress a sequence of distinct incident edges into a trail by staying put
at steps whose two named end vertices agree. -/
private theorem compress (m : ℕ) (v : ℕ → V) (e : Fin m ↪ G.edgeSet)
    (left : ∀ i, v i.val ∈ (e i).val) (right : ∀ i, v (i.val+1) ∈ (e i).val) :
    ∃ w : G.Walk (v 0) (v m), w.IsTrail ∧ w.length ≤ m ∧
      (∀ i ≤ m, v i ∈ w.support) ∧ (∀ d ∈ w.edges, ∃ i, d = (e i).val) := by
  induction m generalizing v with
  | zero => exact ⟨.nil, by simp, by simp, by simp, by simp⟩
  | succ m ih =>
    let es : Fin m ↪ G.edgeSet := ⟨fun i => e i.succ, e.injective.comp (Fin.succ_injective m)⟩
    obtain ⟨w,hw,hl,supp,edges⟩ := ih (fun i => v (i+1)) es
      (fun i => left i.succ) (fun i => right i.succ)
    have inc : ∀ d ∈ w.edges, ∃ i : Fin (m+1), d=(e i).val := by
      intro d hd
      obtain ⟨i,rfl⟩ := edges d hd
      exact ⟨i.succ,rfl⟩
    by_cases stay : v 0 = v 1
    · refine ⟨w.copy stay.symm rfl,?_,?_,?_,?_⟩
      · simpa using hw
      · simpa using hl.trans (Nat.le_succ m)
      · intro i hi
        rw [Walk.support_copy]
        cases i with
        | zero => rw [stay]; exact supp 0 (by omega)
        | succ i => exact supp i (by omega)
      · simpa using inc
    · have edge : (e 0).val = s(v 0,v 1) :=
        (Sym2.mem_and_mem_iff stay).mp ⟨left 0,right 0⟩
      have adj : G.Adj (v 0) (v 1) := G.mem_edgeSet.mp (edge ▸ (e 0).property)
      refine ⟨w.cons adj,?_,?_,?_,?_⟩
      · apply (Walk.isTrail_cons _ _).mpr
        refine ⟨hw,?_⟩
        intro hm
        obtain ⟨i,he⟩ := edges _ hm
        have hi := e.injective (Subtype.ext (edge.trans he))
        exact Fin.succ_ne_zero i hi.symm
      · simp only [Walk.length_cons]; omega
      · intro i hi
        cases i with
        | zero => simp
        | succ i => exact List.mem_cons_of_mem _ (supp i (by omega))
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | h
        · exact ⟨0,edge.symm⟩
        · exact inc _ h


/-- The edges dominated by a walk are those with at least one endpoint in its support. -/
noncomputable def dominated [Finite V] {x y : V} (w : G.Walk x y) : Finset G.edgeSet := by
  classical
  letI := Fintype.ofFinite V
  exact Finset.univ.filter (fun e : G.edgeSet => ∃ v ∈ w.support, v ∈ e.val)

theorem mem_dominated [Finite V] {x y : V} (w : G.Walk x y) (e : G.edgeSet) :
    e ∈ dominated w ↔ ∃ v ∈ w.support, v ∈ e.val := by
  classical
  simp [dominated]

/-- A line-graph cycle compresses to a possibly trivial closed trail dominating
at least as many edges as there were vertices on the cycle. -/
theorem trail_of_line_cycle [Finite V] {L : ℕ} (hL : 3 ≤ L) (h : cycleGraph L ⊑ G.lineGraph) :
    ∃ (s : V) (w : G.Walk s s), w.IsTrail ∧ w.length ≤ L ∧ L ≤ (dominated w).card := by
  classical
  obtain ⟨c⟩ := h
  let e : Fin L ↪ G.edgeSet := ⟨c,c.injective⟩
  have common (i : Fin L) : ∃ x : V, x ∈ (e i).val ∧ x ∈ (e (next i)).val :=
    (lineGraph_adj_iff_exists.mp (c.toHom.map_rel (next_adj hL i))).2
  choose z zl zr using common
  let x (i : Fin L) := z (prev i)
  let zero : Fin L := ⟨0,by omega⟩
  let v (j : ℕ) := if hj : j < L then x ⟨j,hj⟩ else x zero
  have vv (i : Fin L) : v i.val = x i := dif_pos i.isLt
  have vz : v L = v 0 := by simp [v, zero, show 0 < L by omega]
  have left (i : Fin L) : v i.val ∈ (e i).val := by
    rw [vv]; simpa [x,next_prev] using zr (prev i)
  have right (i : Fin L) : v (i.val+1) ∈ (e i).val := by
    have val : v (i.val+1) = x (next i) := by
      unfold v
      by_cases hi : i.val+1 < L
      · rw [dif_pos hi]
        exact congrArg x (Fin.ext (by simp [val_next,hi]))
      · rw [dif_neg hi]
        exact congrArg x (Fin.ext (by simp [val_next,hi,zero]))
    simpa [val,x,prev_next] using zl i
  obtain ⟨w,hw,hl,supp,_⟩ := compress L v e left right
  let q := w.copy rfl vz
  refine ⟨_,q,by simpa [q] using hw,by simpa [q] using hl,?_⟩
  have contain : Finset.univ.map e ⊆ dominated q := by
    intro edge he
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    exact (mem_dominated _ _).mpr ⟨v i.val, by simpa [q] using supp i.val i.isLt.le, left i⟩
  simpa using Finset.card_le_card contain

end DyadicDetour
#print axioms DyadicDetour.trail_of_line_cycle
