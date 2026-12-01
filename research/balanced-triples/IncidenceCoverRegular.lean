import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

namespace IncidenceCoverGraph

variable {C R : Type*}

/-- A column has three slots, while each row has two twins. -/
inductive Vertex (C R : Type*) where
  | slot : C → Fin 3 → Vertex C R
  | left : R → Vertex C R
  | right : R → Vertex C R
  deriving DecidableEq, Fintype

open Vertex

variable (row : C → Fin 3 → R)

def adjacent : Vertex C R → Vertex C R → Prop
  | slot c i, slot d j => c = d ∧ i ≠ j
  | slot c i, left r | slot c i, right r => row c i = r
  | left r, slot c i | right r, slot c i => row c i = r
  | left r, right s | right r, left s => r = s
  | _, _ => False

def graph : SimpleGraph (Vertex C R) where
  Adj := adjacent row
  symm := ⟨by rintro (⟨_,_⟩|⟨_⟩|⟨_⟩) (⟨_,_⟩|⟨_⟩|⟨_⟩) <;> simp [adjacent, eq_comm]⟩
  loopless := ⟨by rintro (⟨_,_⟩|⟨_⟩|⟨_⟩) <;> simp [adjacent]⟩

def internal (c : C) : Set (Vertex C R) := {v | ∃ i, v = slot c i}
def external (c : C) (i : Fin 3) : Set (Vertex C R) :=
  {slot c i, left (row c i), right (row c i)}

def Triangle {V : Type*} (G : SimpleGraph V) (t : Set V) : Prop :=
  ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧ t = {x,y,z}

theorem classify (inj : ∀ c, Function.Injective (row c)) {t}
    (ht : Triangle (graph row) t) :
    (∃ c, t = internal c) ∨ ∃ c i, t = external row c i := by
  classical
  obtain ⟨x,y,z,h,k,l,rfl⟩ := ht
  change adjacent row x y at h
  change adjacent row y z at k
  change adjacent row z x at l
  cases x <;> cases y <;> cases z <;> simp only [adjacent] at * <;> try contradiction
  all_goals try (right; unfold external; grind [Set.insert_comm, Set.pair_comm])
  rename_i c i d j e k'
  obtain ⟨rfl,hij⟩ := h
  obtain ⟨rfl,hjk⟩ := k
  left
  refine ⟨c, Set.ext fun v => ?_⟩
  cases v with
  | slot a b =>
    simp [internal]
    fin_cases i <;> fin_cases j <;> fin_cases k' <;> fin_cases b <;> simp_all
  | left _ => simp [internal]
  | right _ => simp [internal]


@[simp] theorem slot_internal (c d : C) (i : Fin 3) :
    (slot c i : Vertex C R) ∈ internal d ↔ c = d := by simp [internal]
@[simp] theorem left_internal (r : R) (d : C) :
    left r ∉ (internal d : Set (Vertex C R)) := by simp [internal]
@[simp] theorem right_internal (r : R) (d : C) :
    right r ∉ (internal d : Set (Vertex C R)) := by simp [internal]
@[simp] theorem slot_external (c d : C) (i j : Fin 3) :
    slot c i ∈ external row d j ↔ c = d ∧ i = j := by simp [external]
@[simp] theorem left_external (r : R) (d : C) (j : Fin 3) :
    left r ∈ external row d j ↔ r = row d j := by simp [external]
@[simp] theorem right_external (r : R) (d : C) (j : Fin 3) :
    right r ∈ external row d j ↔ r = row d j := by simp [external]

def Partition {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ F : Set (Set V), (∀ t ∈ F, Triangle G t) ∧ ∀ v, ∃! t, t ∈ F ∧ v ∈ t

def ExactCover : Prop :=
  ∃ chosen : Set C, ∀ r, ∃! p : C × Fin 3, p.1 ∈ chosen ∧ row p.1 p.2 = r

theorem extract (inj : ∀ c, Function.Injective (row c)) :
    Partition (graph row) → ExactCover row := by
  classical
  rintro ⟨F, hF, cover⟩
  have slot_choice (c : C) (i : Fin 3) :
      external row c i ∈ F ↔ (internal c : Set (Vertex C R)) ∉ F := by
    constructor
    · intro he hi
      have eq := (cover (slot c i)).unique ⟨he, by simp⟩ ⟨hi, by simp⟩
      have hl : left (row c i) ∈ external row c i := by simp
      rw [eq] at hl
      simp at hl
    · intro hi
      obtain ⟨t, ⟨ht,hv⟩, _⟩ := cover (slot c i)
      rcases classify row inj (hF t ht) with ⟨d,rfl⟩ | ⟨d,j,rfl⟩
      · obtain rfl := (slot_internal c d i).mp hv
        contradiction
      · obtain ⟨rfl,rfl⟩ := (slot_external row c d i j).mp hv
        exact ht
  refine ⟨{c | (internal c : Set (Vertex C R)) ∉ F}, fun r => ?_⟩
  obtain ⟨t, ⟨ht,hv⟩, _⟩ := cover (left r)
  rcases classify row inj (hF t ht) with ⟨d,rfl⟩ | ⟨d,j,rfl⟩
  · simp at hv
  · obtain rfl := (left_external row r d j).mp hv
    refine ⟨(d,j), ⟨(slot_choice d j).mp ht,rfl⟩, ?_⟩
    rintro ⟨e,k⟩ ⟨he,hk⟩
    have eq := (cover (left (row d j))).unique
      ⟨(slot_choice e k).mpr he, (left_external row _ _ _).mpr hk.symm⟩ ⟨ht, by simp⟩
    have hs : slot e k ∈ external row e k := by simp
    rw [eq] at hs
    obtain ⟨rfl,rfl⟩ := (slot_external row _ _ _ _).mp hs
    rfl

private theorem internal_triangle (c : C) :
    Triangle (graph row) (internal c) := by
  refine ⟨slot c 0, slot c 1, slot c 2, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩,
    ⟨rfl, by decide⟩, Set.ext fun v => ?_⟩
  cases v with
  | slot a b => fin_cases b <;> simp [internal]
  | left _ => simp [internal]
  | right _ => simp [internal]

private theorem external_triangle (c : C) (i : Fin 3) :
    Triangle (graph row) (external row c i) :=
  ⟨slot c i, left (row c i), right (row c i), rfl, rfl, rfl, rfl⟩

theorem assemble : ExactCover row → Partition (graph row) := by
  classical
  rintro ⟨S, hS⟩
  let F : Set (Set (Vertex C R)) := {t | (∃ c ∉ S, t = internal c) ∨
    ∃ c ∈ S, ∃ i, t = external row c i}
  refine ⟨F, ?_, ?_⟩
  · rintro t (⟨c,_,rfl⟩ | ⟨c,_,i,rfl⟩)
    · exact internal_triangle row c
    · exact external_triangle row c i
  · have twins (v : Vertex C R) (r : R) (hn : ∀ c, v ∉ internal c)
        (he : ∀ c i, v ∈ external row c i ↔ r = row c i) :
        ∃! t, t ∈ F ∧ v ∈ t := by
      obtain ⟨⟨d,j⟩, ⟨hd,hj⟩, huniq⟩ := hS r
      refine ⟨external row d j, ⟨Or.inr ⟨d,hd,j,rfl⟩,(he d j).mpr hj.symm⟩, ?_⟩
      rintro t ⟨(⟨c,_,rfl⟩ | ⟨c,hc,i,rfl⟩), hv⟩
      · exact (hn c hv).elim
      · have eq := huniq (c,i) ⟨hc, ((he c i).mp hv).symm⟩
        cases eq
        rfl
    rintro (⟨c,i⟩|⟨r⟩|⟨r⟩)
    · by_cases hc : c ∈ S
      · refine ⟨external row c i, ⟨Or.inr ⟨c,hc,i,rfl⟩,by simp⟩, ?_⟩
        rintro t ⟨(⟨d,hd,rfl⟩ | ⟨d,_,j,rfl⟩),hv⟩
        · simp_all
        · obtain ⟨rfl,rfl⟩ := (slot_external row _ _ _ _).mp hv
          rfl
      · refine ⟨internal c, ⟨Or.inl ⟨c,hc,rfl⟩,by simp⟩, ?_⟩
        rintro t ⟨(⟨d,_,rfl⟩ | ⟨d,hd,j,rfl⟩),hv⟩
        · obtain rfl := (slot_internal _ _ _).mp hv
          rfl
        · simp_all
    · exact twins _ r (by simp) (by simp)
    · exact twins _ r (by simp) (by simp)

theorem partition_iff_exactCover (inj : ∀ c, Function.Injective (row c)) :
    Partition (graph row) ↔ ExactCover row := ⟨extract row inj, assemble row⟩

section Finite
variable [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

instance : DecidableRel (graph row).Adj := by
  intro u v
  cases u <;> cases v <;> unfold graph <;> dsimp [adjacent] <;> infer_instance

private def slotEmb : C × Fin 3 ↪ Vertex C R where
  toFun p := slot p.1 p.2
  inj' := by rintro ⟨c,i⟩ ⟨d,j⟩ h; cases h; rfl

omit [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R] in
@[simp] private theorem slotEmb_apply (p : C × Fin 3) : (slotEmb p : Vertex C R) = slot p.1 p.2 := rfl

def occurrences (r : R) : Finset (C × Fin 3) := Finset.univ.filter fun p => row p.1 p.2 = r

theorem four_regular (reg : ∀ r, (occurrences row r).card = 3) :
    ∀ v, (graph row).degree v = 4 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | slot c i =>
    let f : Fin 3 ↪ Vertex C R := ⟨slot c, by intro a b h; cases h; rfl⟩
    have hf (j : Fin 3) : f j = slot c j := rfl
    let others := (Finset.univ.erase i).map f
    have hn : (graph row).neighborFinset (slot c i) =
        insert (left (row c i)) (insert (right (row c i)) others) := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]; change adjacent row _ w ↔ _; cases w <;> simp [adjacent, others, hf] <;> grind
    rw [hn]
    have hr : right (row c i) ∉ others := by simp [others, hf]
    have hl : left (row c i) ∉ insert (right (row c i)) others := by simp [others, hf]
    rw [Finset.card_insert_of_notMem hl, Finset.card_insert_of_notMem hr]; simp [others]
  | left r =>
    have hn : (graph row).neighborFinset (left r) =
        insert (right r) ((occurrences row r).map slotEmb) := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]; change adjacent row _ w ↔ _; cases w <;> simp [adjacent, occurrences]; grind
    rw [hn, Finset.card_insert_of_notMem, Finset.card_map, reg]
    simp
  | right r =>
    have hn : (graph row).neighborFinset (right r) =
        insert (left r) ((occurrences row r).map slotEmb) := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]; change adjacent row _ w ↔ _; cases w <;> simp [adjacent, occurrences]; grind
    rw [hn, Finset.card_insert_of_notMem, Finset.card_map, reg]
    simp

end Finite
end IncidenceCoverGraph
