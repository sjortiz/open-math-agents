import TripleInputValidation
import Mathlib.Data.List.Perm.Basic

/-! A total polynomial-time reduction, including arbitrary labels and malformed inputs. -/

namespace TripleConflictEncoding

open Computability Turing BitstringEncoding ComplexityTheory PolyTimeSqrtH4Proof
open CliqueCoverEncoding

private theorem packed_injective {n : ℕ} (row : Fin n → Fin 3 → Fin n) :
    Function.Injective (packed row) :=
  fun _ _ h => Fin.ext (congrArg Prod.fst h)

private theorem asColumn_nodup {n : ℕ} (row : Fin n → Fin 3 → Fin n) :
    (columns row).Nodup := (List.nodup_finRange n).map (packed_injective row)

private theorem entries {n : ℕ} (row : Fin n → Fin 3 → Fin n) (c : Fin n) (i : Fin 3) :
    field i (packed row c) = (row c i).val := by fin_cases i <;> rfl

theorem representation_iff (cs : List Column) (q : ℕ) :
    valid (cs,q) = true ↔ ∃ row : Fin (q*3) → Fin 3 → Fin (q*3),
      (∀ c, Function.Injective (row c)) ∧ cs.Perm (columns row) := by
  classical
  rw [valid_iff]
  constructor
  · rintro ⟨length,ids,good⟩
    let S := cs.toFinset
    have mem (a : ↥S) : a.val ∈ cs := List.mem_toFinset.mp a.property
    let tag (a : ↥S) : Fin (q*3) := ⟨a.val.1,(good _ (mem a)).1⟩
    have hinj : Function.Injective tag := fun a b eq => Subtype.ext
      (List.inj_on_of_nodup_map ids (mem a) (mem b) (congrArg Fin.val eq))
    have nd := List.Nodup.of_map _ ids
    have sizes : Fintype.card ↥S = Fintype.card (Fin (q*3)) := by
      rw [Fintype.card_coe,Fintype.card_fin]
      exact (List.toFinset_card_of_nodup nd).trans length
    let eqv := Equiv.ofBijective tag ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,sizes⟩)
    let row (c : Fin (q*3)) (i : Fin 3) : Fin (q*3) :=
      ⟨field i (eqv.symm c).val,(good _ (mem _)).2.1 i⟩
    have pack (c : Fin (q*3)) : packed row c = (eqv.symm c).val := by
      have idEq : (eqv.symm c).val.1 = c.val := congrArg Fin.val (eqv.apply_symm_apply c)
      apply Prod.ext idEq.symm
      rfl
    refine ⟨row, ?_,(List.perm_ext_iff_of_nodup nd (asColumn_nodup row)).mpr ?_⟩
    · intro c i j h
      exact (good _ (mem (eqv.symm c))).2.2 (congrArg Fin.val h)
    · intro a
      constructor
      · intro ha
        let i : ↥S := ⟨a,List.mem_toFinset.mpr ha⟩
        refine List.mem_map.mpr ⟨eqv i,List.mem_finRange _,?_⟩
        rw [pack,eqv.symm_apply_apply]
      · intro ha
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
        rw [pack]
        exact mem _
  · rintro ⟨row,distinct,perm⟩
    refine ⟨by simpa [columns] using perm.length_eq,?_,?_⟩
    · apply (perm.map Prod.fst).nodup_iff.mpr
      rw [columns,List.map_map]
      exact (List.nodup_finRange _).map Fin.val_injective
    · intro a ha
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp ha)
      refine ⟨c.isLt,fun i => (entries row c i).symm ▸ (row c i).isLt,?_⟩
      intro i j he
      change field i (packed row c) = field j (packed row c) at he
      rw [entries,entries] at he
      exact distinct c (Fin.ext he)

private theorem perm_accepts {as bs : List Column} (h : as.Perm bs) (q : ℕ) :
    Accepts (compile (as,q)) ↔ Accepts (compile (bs,q)) := by
  have edges : (conflicts as).Perm (conflicts bs) := ((h.product h).filter keep).map _
  have out : (expand (conflicts as)).Perm (expand (conflicts bs)) := edges.flatMap (fun _ _ => List.Perm.refl _)
  change (∃ T : Finset Label, T.card ≤ q+q+(conflicts as).length ∧
        ∀ e ∈ expand (conflicts as), e.1 ∈ T ∨ e.2 ∈ T) ↔
    (∃ T : Finset Label, T.card ≤ q+q+(conflicts bs).length ∧
        ∀ e ∈ expand (conflicts bs), e.1 ∈ T ∨ e.2 ∈ T)
  rw [edges.length_eq]
  exact exists_congr fun _ => and_congr_right fun _ => forall_congr' fun _ =>
    imp_congr_left out.mem_iff

/-- The source language is independent of column order and requires a well-formed exact cover. -/
def HasExactCover (input : List Column × ℕ) : Prop :=
  ∃ row : Fin (input.2*3) → Fin 3 → Fin (input.2*3),
    (∀ c, Function.Injective (row c)) ∧ input.1.Perm (columns row) ∧
      ∃ chosen : Set (Fin (input.2*3)), ∀ r,
        ∃! z : Fin (input.2*3) × Fin 3, z.1 ∈ chosen ∧ row z.1 z.2 = r

/-- One edge and budget zero is the fixed negative output for malformed inputs. -/
def reject : List OutputEdge × ℕ := ([(original 0,original 1)],0)

private theorem rejects : ¬ Accepts reject := by
  rintro ⟨S,hs,hcover⟩
  have he : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
  subst S
  simpa [reject] using hcover (original 0,original 1) (by simp [reject])

def totalCompile (input : List Column × ℕ) : List OutputEdge × ℕ :=
  if valid input then compile input else reject

theorem total_time : IsPolyTime totalCompile :=
  isPolyTime_ite valid_time compile_time (isPolyTime_const reject)

theorem total_correct (input : List Column × ℕ) :
    Accepts (totalCompile input) ↔ HasExactCover input := by
  obtain ⟨cs,q⟩ := input
  by_cases hv : valid (cs,q) = true
  · obtain ⟨row,dist,perm⟩ := (representation_iff cs q).mp hv
    simp only [totalCompile,hv,if_true]
    constructor
    · intro h
      exact ⟨row,dist,perm,(compile_correct q row dist).mp ((perm_accepts perm q).mp h)⟩
    · rintro ⟨r,distinct,p,h⟩
      exact (perm_accepts p q).mpr ((compile_correct q r distinct).mpr h)
  · have no : ¬ HasExactCover (cs,q) := by
      rintro ⟨r,distinct,perm,_⟩
      exact hv ((representation_iff cs q).mpr ⟨r,distinct,perm⟩)
    simpa [totalCompile,hv,rejects] using no

/-- Any polynomial-time decider for the emitted decision predicate transfers to this
exact-cover language by ordinary deterministic polynomial-time composition. -/
theorem transfer (d : List OutputEdge × ℕ → Bool) (hd : IsPolyTime d)
    (spec : ∀ z, d z = true ↔ Accepts z) :
    ∃ f : List Column × ℕ → Bool, IsPolyTime f ∧ ∀ x, f x = true ↔ HasExactCover x :=
  ⟨fun x => d (totalCompile x),isPolyTime_comp total_time hd,
    fun x => (spec (totalCompile x)).trans (total_correct x)⟩

#print axioms representation_iff
#print axioms total_time
#print axioms total_correct
#print axioms transfer
end TripleConflictEncoding
