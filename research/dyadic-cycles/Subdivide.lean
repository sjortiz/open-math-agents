import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic
open SimpleGraph
namespace DyadicHamilton
variable {V : Type*} (G : SimpleGraph V)
abbrev Point := V ⊕ G.Dart

def adj : Point G → Point G → Prop
  | .inl _, .inl _ => False
  | .inl x, .inr d | .inr d, .inl x => x = d.fst
  | .inr a, .inr b => a.symm = b

def sub : SimpleGraph (Point G) where
  Adj := adj G
  symm := ⟨by rintro (x|a) (y|b) h <;> try exact h
              change a.symm = b at h
              subst b
              exact a.symm_symm⟩
  loopless := ⟨by rintro (x|a)
                  · exact id
                  · exact a.symm_ne⟩

abbrev old (x : V) : Point G := .inl x
abbrev port (d : G.Dart) : Point G := .inr d

private theorem no_uturn {T : Type*} {H : SimpleGraph T} {a b c d : T}
    {h : H.Adj a b} {k : H.Adj b c} {p : H.Walk c d} (ht : ((p.cons k).cons h).IsTrail) : a ≠ c := by
  rintro rfl
  have h' := (Walk.isTrail_cons _ _).mp ht |>.2
  exact h' (by simp [Sym2.eq_swap (a := a) (b := b)])

theorem project {a b : V} (p : (sub G).Walk (old G a) (old G b)) (ht : p.IsTrail) :
    ∃ q : G.Walk a b, p.length = 3*q.length ∧
      (∀ x ∈ q.support, old G x ∈ p.support) ∧ (p.IsPath → q.IsPath) := by
  generalize he : p.length = k
  induction k using Nat.strong_induction_on generalizing a b with
  | _ k ih =>
    cases p with
    | nil =>
      exact ⟨.nil, by simpa using he.symm, by simp, by simp⟩
    | @cons _ u _ h p =>
      cases u with
      | inl u => exact False.elim h
      | inr d =>
        change a = d.fst at h
        obtain ⟨u,k₁,r,rfl⟩ := Walk.exists_eq_cons_of_ne (by simp [old]) p
        cases u with
        | inl u =>
          change u = d.fst at k₁
          exact (no_uturn ht (by congr 1; exact h.trans k₁.symm)).elim
        | inr e =>
          change d.symm = e at k₁
          subst e
          obtain ⟨u,k₂,q,rfl⟩ := Walk.exists_eq_cons_of_ne (by simp [old]) r
          cases u with
          | inr e =>
            change d.symm.symm = e at k₂
            rw [d.symm_symm] at k₂
            exact (no_uturn ht.of_cons (congrArg Sum.inr k₂)).elim
          | inl u =>
            change u = d.snd at k₂
            have hab : G.Adj a u := h ▸ k₂ ▸ d.adj
            have hlen : k = q.length + 3 := by exact he.symm
            obtain ⟨q',l,hs,hp⟩ := ih q.length (by omega) q ht.of_cons.of_cons.of_cons rfl
            refine ⟨q'.cons hab,by simp [hlen,l]; omega,?_,?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl|hx
              · simp
              · change old G x ∈ old G a :: port G d :: port G d.symm :: q.support
                simp [hs x hx]
            · intro hpath
              apply (hp hpath.of_cons.of_cons.of_cons).cons
              intro hx
              have hnot := (Walk.cons_isPath_iff ..).mp hpath |>.2
              apply hnot
              change old G a ∈ port G d :: port G d.symm :: q.support
              simp [hs a hx]

private theorem cycle_old {v : Point G} (c : (sub G).Walk v v) (hc : c.IsCycle) :
    ∃ x, old G x ∈ c.support := by
  cases v with
  | inl a => exact ⟨a,c.start_mem_support⟩
  | inr d =>
    cases c with
    | nil => exact (hc.ne_nil rfl).elim
    | @cons _ u _ h p =>
      cases u with
      | inl a => exact ⟨a,by simp [old]⟩
      | inr e =>
        change d.symm = e at h
        subst e
        obtain ⟨u,h',q,rfl⟩ := Walk.exists_eq_cons_of_ne (by simpa using d.symm_ne) p
        cases u with
        | inl a => exact ⟨a, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q.start_mem_support)⟩
        | inr a =>
          change d.symm.symm = a at h'
          rw [d.symm_symm] at h'
          exact (no_uturn hc.isTrail (congrArg Sum.inr h')).elim

theorem sub_cycle_three {v : Point G} (c : (sub G).Walk v v) (hc : c.IsCycle) :
    3 ∣ c.length := by
  classical
  obtain ⟨x,hx⟩ := cycle_old G c hc
  obtain ⟨q,h,_,_⟩ := project G (c.rotate (old G x) hx) (hc.rotate hx).isTrail
  exact ⟨q.length,by simpa using h⟩

def expand : {a b : V} → G.Walk a b → (sub G).Walk (old G a) (old G b)
  | _,_,.nil => .nil
  | a,_,.cons (v := b) h q =>
    let d : G.Dart := ⟨(a,b),h⟩
    Walk.cons (v := port G d) rfl (Walk.cons (v := port G d.symm) rfl
      (Walk.cons (v := old G b) rfl (expand q)))

@[simp] theorem length_expand {a b : V} (p : G.Walk a b) : (expand G p).length = 3*p.length := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    change (expand G p).length+3 = 3*(p.length+1)
    omega

@[simp] theorem old_expand {x a b : V} (p : G.Walk a b) :
    old G x ∈ (expand G p).support ↔ x ∈ p.support := by
  induction p with
  | nil => simp [expand,old]
  | @cons a b c h p ih =>
    let d : G.Dart := ⟨(a,b),h⟩
    change old G x ∈ old G a :: port G d :: port G d.symm :: (expand G p).support ↔ x ∈ a :: p.support
    simpa only [List.mem_cons,old,port,Sum.inl.injEq,Sum.inl_ne_inr,false_or] using or_congr (Iff.rfl : x=a ↔ _) ih

theorem port_expand {d : G.Dart} {a b : V} (p : G.Walk a b) (h : port G d ∈ (expand G p).support) :
    d.fst ∈ p.support ∧ d.snd ∈ p.support := by
  induction p with
  | nil => simp [expand,port,old] at h
  | @cons a b c hab p ih =>
    let e : G.Dart := ⟨(a,b),hab⟩
    change port G d ∈ old G a :: port G e :: port G e.symm :: (expand G p).support at h
    simp only [List.mem_cons, port, old, Sum.inr.injEq,
      Sum.inr_ne_inl, false_or] at h
    rcases h with rfl | rfl | h
    · exact ⟨by simp [e], List.mem_cons_of_mem _ p.start_mem_support⟩
    · exact ⟨List.mem_cons_of_mem _ p.start_mem_support, by simp [e]⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩

theorem expand_path {a b : V} {p : G.Walk a b} (hp : p.IsPath) : (expand G p).IsPath := by
  induction p with
  | nil => simp [expand]
  | @cons a b c hab p ih =>
    let d : G.Dart := ⟨(a,b),hab⟩
    obtain ⟨hp,ha⟩ := (Walk.cons_isPath_iff ..).mp hp
    have hd : port G d ∉ (expand G p).support := fun h => ha (port_expand G p h).1
    have hr : port G d.symm ∉ (expand G p).support := fun h => ha (port_expand G p h).2
    apply Walk.IsPath.cons
    · apply Walk.IsPath.cons
      · exact (ih hp).cons hr
      · change port G d ∉ port G d.symm :: (expand G p).support
        simp [port,d.symm_ne.symm,hd]
    · change old G a ∉ port G d :: port G d.symm :: (expand G p).support
      simp only [List.mem_cons,old_expand,ha,or_false]
      simp [old,port]

theorem sub_path_lengths (a b : V) (l : ℕ) :
    (∃ p : (sub G).Walk (old G a) (old G b), p.IsPath ∧ p.length = l) ↔
      ∃ q : G.Walk a b, q.IsPath ∧ l = 3*q.length := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨q,h,_,hq⟩ := project G p hp.isTrail
    exact ⟨q,hq hp,h⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨expand G q,expand_path G hq,length_expand G q⟩

end DyadicHamilton
#print axioms DyadicHamilton.sub_cycle_three
