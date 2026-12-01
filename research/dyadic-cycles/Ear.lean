import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic
open SimpleGraph
namespace DyadicHamilton
universe u
variable {V : Type u} (G : SimpleGraph V) (r : V)

def leafAdj : Option V → Option V → Prop
  | some a,some b => G.Adj a b
  | none,some a | some a,none => a=r
  | none,none => False

def leaf : SimpleGraph (Option V) where
  Adj := leafAdj G r
  symm := ⟨by rintro (_|a) (_|b) h <;> try exact h
              exact h.symm⟩
  loopless := ⟨by rintro (_|a)
                  · exact id
                  · exact G.loopless.irrefl a⟩

def incl : G →g leaf G r := ⟨some,fun h => h⟩
private theorem unique_neighbor {x} (h : (leaf G r).Adj none x) : x = some r := by
  cases x with
  | none => exact False.elim h
  | some a => exact congrArg some h

private theorem leaf_project {a b : V} (p : (leaf G r).Walk (some a) (some b))
    (h : none ∉ p.support) : ∃ q : G.Walk a b, q.map (incl G r) = p := by
  generalize he : p.length = k
  induction k generalizing a b with
  | zero =>
    cases p with
    | nil => exact ⟨.nil,rfl⟩
    | cons h p => simp at he
  | succ k ih =>
    cases p with
    | nil => simp at he
    | @cons _ x _ h' p =>
      cases x with
      | none => exact (h (List.mem_cons_of_mem _ p.start_mem_support)).elim
      | some v =>
        obtain ⟨q,rfl⟩ := ih p (fun h' => h (List.mem_cons_of_mem _ h')) (by simpa using he)
        exact ⟨q.cons h',rfl⟩

theorem leaf_cycles {v} (c : (leaf G r).Walk v v) (h : c.IsCycle) :
    ∃ w, ∃ p : G.Walk w w, p.IsCycle ∧ c.length = p.length := by
  classical
  have avoid : none ∉ c.support := by
    intro hm
    let d := c.rotate none hm
    have hd : d.IsCycle := h.rotate hm
    exact hd.snd_ne_penultimate ((unique_neighbor G r (d.adj_snd hd.not_nil)).trans
      (unique_neighbor G r (d.adj_penultimate hd.not_nil).symm).symm)
  cases v with
  | none => exact (avoid c.start_mem_support).elim
  | some w =>
    obtain ⟨p,rfl⟩ := leaf_project G r c avoid
    exact ⟨w,p,h.of_map,Walk.length_map ..⟩

def HasPathLength {T : Type*} (H : SimpleGraph T) (a b : T) (l : ℕ) :=
  ∃ p : H.Walk a b, p.IsPath ∧ p.length = l

theorem leaf_paths (t : V) (l : ℕ) :
    HasPathLength (leaf G r) none (some t) l ↔
      ∃ k, HasPathLength G r t k ∧ l=k+1 := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨w,h,q,rfl⟩ := Walk.exists_eq_cons_of_ne (by simp) p
    have e := unique_neighbor G r h
    subst w
    obtain ⟨hq,hm⟩ := (Walk.cons_isPath_iff ..).mp hp
    obtain ⟨q,rfl⟩ := leaf_project G r q hm
    exact ⟨q.length,⟨q,hq.of_map,rfl⟩,by change (q.map (incl G r)).length+1=q.length+1; simp⟩
  · rintro ⟨k,⟨q,hq,rfl⟩,rfl⟩
    let p := q.map (incl G r)
    have ha : (leaf G r).Adj none ((incl G r) r) := rfl
    refine ⟨p.cons ha,(hq.map (f := incl G r) (Option.some_injective _)).cons ?_,?_⟩
    · simp [Walk.support_map,incl]
    · change p.length+1 = q.length+1
      simp [p]

structure EarData (T : Type u) where
  U : Type u
  graph : SimpleGraph U
  tip : U
  old : T → U

def ear (m : ℕ) : EarData V :=
  match m with
  | 0 => ⟨V,G,r,id⟩
  | m+1 => let A := ear m
           ⟨Option A.U, leaf A.graph A.tip, none, some ∘ A.old⟩

theorem ear_paths (m : ℕ) (t : V) (l : ℕ) :
    let A := ear G r m
    HasPathLength A.graph A.tip (A.old t) l ↔ ∃ k, HasPathLength G r t k ∧ l = m+k := by
  induction m generalizing l with
  | zero => simp [ear]
  | succ m ih =>
    change HasPathLength (leaf _ _) none (some _) l ↔ _
    rw [leaf_paths]
    constructor
    · rintro ⟨k,h,rfl⟩
      obtain ⟨d,hd,e⟩ := (ih k).mp h
      exact ⟨d,hd,by omega⟩
    · rintro ⟨d,h,rfl⟩
      exact ⟨m+d,(ih _).mpr ⟨d,h,rfl⟩,by omega⟩

theorem ear_cycles (m : ℕ) {v} (c : (ear G r m).graph.Walk v v) (hc : c.IsCycle) :
    ∃ w, ∃ p : G.Walk w w, p.IsCycle ∧ c.length = p.length := by
  induction m with
  | zero => exact ⟨v,c,hc,rfl⟩
  | succ m ih =>
    obtain ⟨w,p,hp,he⟩ := leaf_cycles _ _ c hc
    obtain ⟨w',p',hp',he'⟩ := ih p hp
    exact ⟨w',p',hp',he.trans he'⟩

end DyadicHamilton
