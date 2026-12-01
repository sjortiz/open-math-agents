import TripleConflictEncoding
import EncodedCoverDecision

/-! Exact correctness of the polynomial-time compiler on square triple incidence systems. -/

namespace TripleConflictEncoding

open CliqueCoverEncoding CliqueCoverSubdivision Finset

variable {n : ℕ} (row : Fin n → Fin 3 → Fin n)

def packed (c : Fin n) : Column := (c.val,(row c 0).val,(row c 1).val,(row c 2).val)
def columns : List Column := (List.finRange n).map (packed row)

private theorem field_packed (c : Fin n) (i : Fin 3) :
    field i (packed row c) = (row c i).val := by fin_cases i <;> rfl

private theorem column_id {a : Column} (h : a ∈ columns row) :
    ∃ c : Fin n, packed row c = a := by
  obtain ⟨c,_,hc⟩ := List.mem_map.mp h
  exact ⟨c,hc⟩

private theorem column_mem (c : Fin n) : packed row c ∈ columns row :=
  List.mem_map.mpr ⟨c,List.mem_finRange _,rfl⟩

theorem conflict_spec (u v : ℕ) :
    (u,v) ∈ conflicts (columns row) ↔ ∃ e : Conflict row, u = e.val.1.val ∧ v = e.val.2.val := by
  rw [mem_conflicts]
  constructor
  · rintro ⟨a,ha,b,hb,rfl,rfl,lt,i,j,same⟩
    obtain ⟨c,rfl⟩ := column_id row ha
    obtain ⟨d,rfl⟩ := column_id row hb
    rw [field_packed,field_packed] at same
    exact ⟨⟨(c,d),lt,i,j,Fin.ext same⟩,rfl,rfl⟩
  · rintro ⟨⟨⟨c,d⟩,lt,i,j,same⟩,rfl,rfl⟩
    exact ⟨_,column_mem row c,_,column_mem row d,rfl,rfl,lt,i,j, by
      rw [field_packed,field_packed,same]⟩

private theorem conflicts_nodup {cs : List Column} (h : (cs.map Prod.fst).Nodup) :
    (conflicts cs).Nodup := by
  have hn := List.Nodup.of_map _ h
  have inj := List.inj_on_of_nodup_map h
  refine (List.Nodup.filter keep (hn.product hn)).map_on ?_
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  have p := List.mem_product.mp (List.mem_filter.mp hab).1
  have q := List.mem_product.mp (List.mem_filter.mp hcd).1
  have ids : (a.1,b.1) = (c.1,d.1) := he
  have leftId : a.1 = c.1 := congrArg (fun p : ℕ × ℕ => p.1) ids
  have rightId : b.1 = d.1 := congrArg (fun p : ℕ × ℕ => p.2) ids
  exact Prod.ext (inj (x := a) p.1 (y := c) q.1 leftId) (inj (x := b) p.2 (y := d) q.2 rightId)

private theorem distinct_conflicts : (conflicts (columns row)).Nodup := by
  apply conflicts_nodup
  rw [columns,List.map_map]
  exact (List.nodup_finRange n).map Fin.val_injective

private def vertEquiv (k : ℕ) : Fin k ≃ ↥(Finset.range k) where
  toFun x := ⟨x.val,Finset.mem_range.mpr x.isLt⟩
  invFun x := ⟨x.val,Finset.mem_range.mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem bounds (e : Edge) (h : e ∈ conflicts (columns row)) :
    e.1 ∈ Finset.range n ∧ e.2 ∈ Finset.range n := by
  obtain ⟨a,hl,hr⟩ := (conflict_spec row e.1 e.2).mp h
  exact ⟨Finset.mem_range.mpr (hl ▸ a.val.1.isLt),Finset.mem_range.mpr (hr ▸ a.val.2.isLt)⟩

private theorem noLoops (e : Edge) (h : e ∈ conflicts (columns row)) : e.1 ≠ e.2 := by
  obtain ⟨a,hl,hr⟩ := (conflict_spec row e.1 e.2).mp h
  exact fun eq => a.property.1.ne (Fin.ext (hl.symm.trans (eq.trans hr)))

/-- The explicit compiler's binary-encoded output is a yes-instance exactly when the input
triples have an exact cover. Each column has three distinct rows, and the number of rows and
columns is 3q. No bound on the number of conflicts is assumed. -/
theorem compile_correct (q : ℕ) (row : Fin (q*3) → Fin 3 → Fin (q*3))
    (distinct : ∀ c, Function.Injective (row c)) :
    Accepts (compile (columns row,q)) ↔
      ∃ chosen : Set (Fin (q*3)),
        ∀ r, ∃! z : Fin (q*3) × Fin 3, z.1 ∈ chosen ∧ row z.1 z.2 = r := by
  classical
  let n := q * 3
  let es := conflicts (columns row)
  let vs := Finset.range n
  let E := vertEquiv n
  have nsize : Fintype.card (Fin n) = q*3 := Fintype.card_fin _
  have enough : q ≤ Fintype.card (Fin n) := by rw [nsize]; omega
  have abstract := exactCover_iff_clique_threshold row q nsize enough distinct
  rw [conflictSubdivision,clique_threshold_iff _ _ (fun e : Conflict row => e.property.1.ne)] at abstract
  have budget : Fintype.card (Fin n) - q = q+q := by rw [nsize]; omega
  rw [budget] at abstract
  change Accepts (encode (es,q+q)) ↔ _
  rw [accepts_iff_transversal vs es (bounds row) (noLoops row),
    encoded_threshold_iff vs es (bounds row) (distinct_conflicts row) (noLoops row),
    abstract]
  constructor
  · rintro ⟨A,hA,hsize⟩
    refine ⟨A.map E.symm.toEmbedding, ?_, by simpa using hsize⟩
    intro edge
    have mem : (edge.val.1.val,edge.val.2.val) ∈ es :=
      (conflict_spec row _ _).mpr ⟨edge,rfl,rfl⟩
    let e : InputEdge es := ⟨_,List.mem_toFinset.mpr mem⟩
    rcases hA e with h|h
    · exact Or.inl (Finset.mem_map.mpr ⟨_,h,rfl⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨_,h,rfl⟩)
  · rintro ⟨A,hA,hsize⟩
    refine ⟨A.map E.toEmbedding, ?_, by simpa using hsize⟩
    intro e
    obtain ⟨edge,hl,hr⟩ := (conflict_spec row e.val.1 e.val.2).mp (List.mem_toFinset.mp e.property)
    rcases hA edge with h|h
    · exact Or.inl (Finset.mem_map.mpr ⟨_,h,Subtype.ext hl.symm⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨_,h,Subtype.ext hr.symm⟩)

#print axioms compile_correct
end TripleConflictEncoding
