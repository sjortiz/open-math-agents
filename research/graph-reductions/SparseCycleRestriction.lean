import RawCliqueDecision
import SubdivisionCycles

/-! The clique-hard family also avoids every power-of-two cycle from Erdős 64. -/

namespace CliqueCoverEncoding

open SimpleGraph Finset CliqueCoverSubdivision TripleConflictEncoding

variable (es : List Edge) (order : ∀ e ∈ es, e.1 < e.2)

private abbrev Base := (⊤ : SimpleGraph ↥(vertices es))
private abbrev lft := left (vertices es) es (endpointBounds es)
private abbrev rgt := right (vertices es) es (endpointBounds es)

private def forward (e : InputEdge es) : (Base es).Dart :=
  ⟨(lft es e,rgt es e),fun h => (order _ (List.mem_toFinset.mp e.property)).ne (congrArg Subtype.val h)⟩

private theorem forward_injective : Function.Injective (forward es order) := by
  intro e f h
  apply Subtype.ext
  exact congrArg (fun d : (Base es).Dart => (d.fst.val,d.snd.val)) h

private theorem opposite {e f : InputEdge es} : forward es order e ≠ (forward es order f).symm := by
  intro h
  have he := order e.val (List.mem_toFinset.mp e.property)
  have hf := order f.val (List.mem_toFinset.mp f.property)
  have h1 : e.val.1 = f.val.2 := congrArg (fun d : (Base es).Dart => d.fst.val) h
  have h2 : e.val.2 = f.val.1 := congrArg (fun d : (Base es).Dart => d.snd.val) h
  omega

private def dartLabel : Point (↥(vertices es)) (InputEdge es) → DyadicHamilton.Point (Base es)
  | .inl v => .inl v
  | .inr (.inl e) => .inr (forward es order e)
  | .inr (.inr e) => .inr (forward es order e).symm

private theorem dartLabel_injective : Function.Injective (dartLabel es order) := by
  rintro (a|a|a) (b|b|b) h <;> simp only [dartLabel,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq] at h ⊢
  all_goals first
    | exact h
    | exact forward_injective es order h
    | exact opposite es order h
    | exact opposite es order h.symm
    | exact forward_injective es order (by simpa using congrArg (fun d : (Base es).Dart => d.symm) h)

include order in
private theorem dartCopy :
    graph (lft es) (rgt es) ⊑ DyadicHamilton.sub (Base es) := by
  refine ⟨⟨⟨dartLabel es order,?_⟩,dartLabel_injective es order⟩⟩
  rintro (a|a|a) (b|b|b) h <;> first
    | exact False.elim h
    | exact h
    | cases h; rfl

include order in
theorem expanded_cycle_length {v : ↥(vertices (expand es))}
    (walk : (rawGraph (expand es)).Walk v v) (cycle : walk.IsCycle) : 3 ∣ walk.length := by
  obtain ⟨embed⟩ := (raw_subdivision_copy es).trans (dartCopy es order)
  have mapped := (SimpleGraph.Walk.isCycle_map_iff_of_injective embed.injective).mpr cycle
  simpa using DyadicHamilton.sub_cycle_three (Base es) (walk.map embed.toHom) mapped

include order in
theorem no_dyadic_cycle {v : ↥(vertices (expand es))}
    (walk : (rawGraph (expand es)).Walk v v) (cycle : walk.IsCycle) (k : ℕ) :
    walk.length ≠ 2^k := by
  intro eq
  have dvd := expanded_cycle_length es order walk cycle
  rw [eq] at dvd
  exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dvd)

#print axioms expanded_cycle_length
#print axioms no_dyadic_cycle

/-- Every simple cycle of this edge list has length divisible by three. -/
def OnlyThreeCycles (es : List OutputEdge) : Prop :=
  ∀ v (w : (rawGraph es).Walk v v), w.IsCycle → 3 ∣ w.length

private theorem reject_cycles : OnlyThreeCycles reject.1 := by
  intro v w hw
  have bound := hw.isPath_tail.length_lt
  have size : Fintype.card ↥(vertices reject.1) = 2 := by rw [Fintype.card_coe]; decide
  rw [size] at bound
  have full := w.length_tail_add_one hw.not_nil
  have min := hw.three_le_length
  omega

theorem total_cycle_restriction (input : List Column × ℕ) : OnlyThreeCycles (totalCompile input).1 := by
  by_cases hv : valid input = true
  · have eq : totalCompile input = compile input := if_pos hv
    rw [eq]
    refine fun v w hw => expanded_cycle_length (conflicts input.1) ?_ w hw
    intro e he
    obtain ⟨_,_,_,_,_,_,hlt,_⟩ := (mem_conflicts input.1 _ _).mp he
    exact hlt
  · have eq : totalCompile input = reject := if_neg hv
    rw [eq]
    exact reject_cycles

/-- A polynomial-time solver need be correct only on the restricted output graphs. -/
theorem restricted_solver_transfer (d : List OutputEdge × ℕ → Bool) (hd : ComplexityTheory.IsPolyTime d)
    (spec : ∀ z, (rawGraph z.1).CliqueFree 3 → OnlyThreeCycles z.1 → (d z = true ↔ cliqueAccepts z)) :
    ∃ f : List Column × ℕ → Bool, ComplexityTheory.IsPolyTime f ∧ ∀ x, f x = true ↔ HasExactCover x :=
  ⟨fun x => d (totalCompile x),PolyTimeSqrtH4Proof.isPolyTime_comp total_time hd,fun x =>
    (spec _ (total_clique_correct x).1 (total_cycle_restriction x)).trans (total_clique_correct x).2⟩

#print axioms total_cycle_restriction
#print axioms restricted_solver_transfer
end CliqueCoverEncoding
