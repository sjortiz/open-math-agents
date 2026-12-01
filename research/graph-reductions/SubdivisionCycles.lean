import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic
/-! Cycle lengths in the two-subdivision of a simple graph. Proof shared with the Erdős 64 formalization. -/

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

end DyadicHamilton
