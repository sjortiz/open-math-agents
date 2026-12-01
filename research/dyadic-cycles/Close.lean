import Ear
import Subdivide

open SimpleGraph
namespace DyadicHamilton

/-
The edge-removal lemma below is from LeftToSolve, reductions/Erdos64.erdos_64.R3.H1.R2.lean,
theorem OMA.R_Erdos64_erdos_64_R3_H1_R2.deleteCycleEdge.
Source repository lefttosolve2/open-math-agents, Apache-2.0.
-/
theorem deleteCycleEdge {W : Type*} {K : SimpleGraph W} {x y w : W}
    (c : K.Walk w w) (hc : c.IsCycle) (used : s(x,y) ∈ c.edges) :
    ∃ r : K.Walk x y, r.IsPath ∧ r.length + 1 = c.length ∧ s(x,y) ∉ r.edges := by
  classical
  have mx := c.fst_mem_support_of_mem_edges used
  have my := c.snd_mem_support_of_mem_edges used
  have xy := (c.adj_of_mem_edges used).ne
  let d := c.rotate x mx
  have hd : d.IsCycle := hc.rotate mx
  have edge : s(x,y) ∈ d.edges := (c.rotate_edges x mx).mem_iff.mpr used
  have ym : y ∈ d.support := by simpa [d] using my
  let P := d.takeUntil y ym
  let Q := d.dropUntil y ym
  have eq : P.append Q = d := Walk.take_spec d ym
  have hp : P.IsPath := hd.isPath_takeUntil ym
  have hq : Q.IsPath := (show (P.append Q).IsCycle from eq ▸ hd).isPath_of_append_right
    (Walk.not_nil_of_ne xy)
  have sum : P.length + Q.length = c.length := by
    rw [← Walk.length_append,eq]
    exact c.length_rotate x mx
  have lo := hc.three_le_length
  rw [← eq,Walk.edges_append,List.mem_append] at edge
  rcases edge with p | q
  · have lp := hp.length_eq_one_of_mem_edges p
    have reverse : Q.reverse.length = Q.length := Walk.length_reverse Q
    refine ⟨Q.reverse,hq.reverse,by omega,fun h => ?_⟩
    have := hq.reverse.length_eq_one_of_mem_edges h
    omega
  · have lq := hq.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ q)
    refine ⟨P,hp,by omega,fun h => ?_⟩
    have := hp.length_eq_one_of_mem_edges h
    omega

def HasCycleLength {V : Type*} (G : SimpleGraph V) (l : ℕ) :=
  ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = l

theorem close_cycle {V : Type*} (G : SimpleGraph V) (x y : V) (hne : x ≠ y) {l : ℕ} (hl : 3 ≤ l) :
    HasCycleLength (G ⊔ edge x y) l ↔
      HasCycleLength G l ∨ ∃ k, HasPathLength G x y k ∧ l=k+1 := by
  let K := G ⊔ edge x y
  have emb : G ≤ K := le_sup_left
  have real {a b : V} (p : K.Walk a b) (hn : s(x,y) ∉ p.edges) :
      ∀ e ∈ p.edges, e ∈ G.edgeSet := by
    rintro ⟨i,j⟩ hm
    rcases (p.edges_subset_edgeSet hm : K.Adj i j) with ha|he
    · exact ha
    · rcases (edge_adj x y i j).mp he with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
      · exact (hn hm).elim
      · exact (hn (Sym2.eq_swap ▸ hm)).elim
  constructor
  · rintro ⟨v,p,hp,rfl⟩
    by_cases used : s(x,y) ∈ p.edges
    · obtain ⟨q,hq,len,avoid⟩ := deleteCycleEdge p hp used
      exact Or.inr ⟨q.length,⟨q.transfer G (real q avoid),hq.transfer _,Walk.length_transfer ..⟩,len.symm⟩
    · exact Or.inl ⟨v,p.transfer G (real p used),hp.transfer _,Walk.length_transfer ..⟩
  · rintro (⟨v,p,hp,rfl⟩|⟨k,⟨p,hp,rfl⟩,rfl⟩)
    · exact ⟨v,p.mapLe emb,hp.mapLe emb,Walk.length_mapLe ..⟩
    · let q := p.mapLe emb
      have hq : q.IsPath := hp.mapLe emb
      have len : q.length = p.length := Walk.length_mapLe ..
      have h : K.Adj y x := Or.inr ((edge_adj x y _ _).mpr ⟨Or.inr ⟨rfl,rfl⟩,hne.symm⟩)
      refine ⟨y,q.cons h,(Walk.cons_isCycle_iff _ _).mpr ⟨hq,?_⟩,by change q.length+1 = p.length+1; omega⟩
      intro hm
      have short := hq.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ hm)
      omega

variable {V : Type*} (G : SimpleGraph V) (s t : V)

def coreEar (m : ℕ) := ear (sub G) (old G s) m

def gadget (m : ℕ) : SimpleGraph (coreEar G s m).U :=
  let A := coreEar G s m
  A.graph ⊔ edge A.tip (A.old (old G t))

theorem spectrum {m l : ℕ} (hm : 0 < m) (hl : 3 ≤ l) (hn : ¬ 3 ∣ l) :
    HasCycleLength (gadget G s t m) l ↔
      ∃ p : G.Walk s t, p.IsPath ∧ l = (m+1)+3*p.length := by
  let A := coreEar G s m
  have neq : A.tip ≠ A.old (old G t) := by
    cases m with
    | zero => omega
    | succ m => intro h; cases h
  have avoid : ¬ HasCycleLength A.graph l := by
    rintro ⟨a,c,hc,rfl⟩
    obtain ⟨_,p,hp,he⟩ := ear_cycles (sub G) (old G s) m c hc
    exact hn (he ▸ sub_cycle_three G p hp)
  rw [gadget, close_cycle _ _ _ neq hl, or_iff_right avoid]
  constructor
  · rintro ⟨d,hd,he⟩
    obtain ⟨u,hu,hdu⟩ := (ear_paths (sub G) (old G s) m (old G t) d).mp hd
    obtain ⟨p,hp,hpl⟩ := (sub_path_lengths G s t u).mp hu
    exact ⟨p,hp,by omega⟩
  · rintro ⟨p,hp,he⟩
    have hu := (sub_path_lengths G s t (3*p.length)).mpr ⟨p,hp,rfl⟩
    exact ⟨m+3*p.length,(ear_paths (sub G) (old G s) m (old G t) _).mpr ⟨_,hu,rfl⟩,by omega⟩

end DyadicHamilton
#print axioms DyadicHamilton.spectrum
