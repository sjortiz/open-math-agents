import RawCliqueDecision

/-! A polynomial-time verifier for clique-transversal certificates on the compiler's graphs. -/

namespace CliqueCoverEncoding

open Computability Turing BitstringEncoding ComplexityTheory PolyTimeSqrtH4Proof TripleConflictEncoding

private theorem product_eq_time {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    [DecidableEq α] [DecidableEq β]
    (a : IsPolyTime (fun p : α × α => decide (p.1=p.2)))
    (b : IsPolyTime (fun p : β × β => decide (p.1=p.2))) :
    IsPolyTime (fun p : (α × β) × (α × β) => decide (p.1=p.2)) := by
  have l := isPolyTime_fst (α := α × β) (β := α × β)
  have r := isPolyTime_snd (α := α × β) (β := α × β)
  have left := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp l isPolyTime_fst)
    (isPolyTime_comp r isPolyTime_fst)) a
  have right := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp l isPolyTime_snd)
    (isPolyTime_comp r isPolyTime_snd)) b
  have h := isPolyTime_ite left right (isPolyTime_const false)
  convert h using 1
  funext x
  by_cases eq : x.1.1 = x.2.1 <;> simp [eq,Prod.ext_iff]

private def present (p : Label × List Label) : Bool :=
  decide (1 ≤ ((p.2.map (fun y => (p.1,y))).filter (fun z => decide (z.1=z.2))).length)

private theorem present_time : IsPolyTime present := by
  have eq := product_eq_time natural_eq_time (product_eq_time natural_eq_time natural_eq_time)
  have pairs := isPolyTime_distribRight (α := Label) (β := Label)
  have size := isPolyTime_comp (isPolyTime_comp pairs (isPolyTime_filter eq)) isPolyTime_listLength
  have h := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (α := Label × List Label) 1) size) isPolyTime_leNat
  exact h

private theorem present_iff (a : Label) (w : List Label) : present (a,w) = true ↔ a ∈ w := by
  simp only [present,decide_eq_true_eq,Nat.one_le_iff_ne_zero]
  simp
  constructor
  · rintro ⟨x,y,z,hi,rfl⟩
    exact hi
  · intro hi
    exact ⟨a.1,a.2.1,a.2.2,hi,rfl⟩

private def covered (p : List Label × OutputEdge) : Bool :=
  if present (p.2.1,p.1) then true else present (p.2.2,p.1)

private theorem covered_time : IsPolyTime covered := by
  have w := isPolyTime_fst (α := List Label) (β := OutputEdge)
  have e := isPolyTime_snd (α := List Label) (β := OutputEdge)
  have a := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp e isPolyTime_fst) w) present_time
  have b := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp e isPolyTime_snd) w) present_time
  exact isPolyTime_ite a (isPolyTime_const true) b

private theorem covered_iff (w : List Label) (e : OutputEdge) :
    covered (w,e) = true ↔ e.1 ∈ w ∨ e.2 ∈ w := by
  unfold covered
  by_cases h : present (e.1,w) = true
  · simp [h,(present_iff _ _).mp h]
  · simp [h,present_iff,mt (present_iff _ _).mpr h]

def verifyCover (p : (List OutputEdge × ℕ) × List Label) : Bool :=
  if p.2.length ≤ p.1.2 then
    decide (((p.1.1.map (fun e => (p.2,e))).filter covered).length = p.1.1.length)
  else false

theorem verify_time : IsPolyTime verifyCover := by
  have z := isPolyTime_fst (α := List OutputEdge × ℕ) (β := List Label)
  have w := isPolyTime_snd (α := List OutputEdge × ℕ) (β := List Label)
  have es := isPolyTime_comp z isPolyTime_fst
  have budget := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp w isPolyTime_listLength)
    (isPolyTime_comp z isPolyTime_snd)) isPolyTime_leNat
  have pairs := isPolyTime_comp (isPolyTime_pair w es) isPolyTime_distribRight
  have count := isPolyTime_comp (isPolyTime_comp pairs (isPolyTime_filter covered_time)) isPolyTime_listLength
  have full := isPolyTime_comp (isPolyTime_pair count (isPolyTime_comp es isPolyTime_listLength)) natural_eq_time
  unfold verifyCover
  simpa only [decide_eq_true_eq] using isPolyTime_ite budget full (isPolyTime_const false)

theorem verify_iff (z : List OutputEdge × ℕ) (w : List Label) : verifyCover (z,w) = true ↔
    w.length ≤ z.2 ∧ ∀ e ∈ z.1, e.1 ∈ w ∨ e.2 ∈ w := by
  have len : (z.1.map (fun e => (w,e))).length = z.1.length := List.length_map _
  unfold verifyCover
  by_cases h : w.length ≤ z.2
  · simp only [h,if_true, decide_eq_true_eq,true_and]
    rw [← len,List.length_filter_eq_length_iff]
    rw [List.forall_mem_map]
    simp only [covered_iff]
  · simp [h]

def endpointList (z : List OutputEdge × ℕ) := z.1.flatMap fun e => [e.1,e.2]

theorem short_certificate (z : List OutputEdge × ℕ) :
    Accepts z ↔ ∃ w : List Label, w.Sublist (endpointList z) ∧ w.Nodup ∧ verifyCover (z,w) = true := by
  classical
  constructor
  · rintro ⟨T,size,hit⟩
    let w := (endpointList z).dedup.filter (fun v => decide (v ∈ T))
    have nd : w.Nodup := (List.nodup_dedup _).filter _
    have mem (x) : x ∈ w ↔ x ∈ endpointList z ∧ x ∈ T := by simp [w]
    have sub : w.toFinset ⊆ T := fun x hx => ((mem x).mp (List.mem_toFinset.mp hx)).2
    refine ⟨w,(List.filter_sublist).trans (List.dedup_sublist _),nd,(verify_iff _ _).mpr ⟨?_,?_⟩⟩
    · rw [← List.toFinset_card_of_nodup nd]
      exact (Finset.card_le_card sub).trans size
    · intro e he
      have a : e.1 ∈ endpointList z := List.mem_flatMap.mpr ⟨e,he,by simp⟩
      have b : e.2 ∈ endpointList z := List.mem_flatMap.mpr ⟨e,he,by simp⟩
      exact (hit e he).imp (fun h => (mem _).mpr ⟨a,h⟩) (fun h => (mem _).mpr ⟨b,h⟩)
  · rintro ⟨w,_,_,ok⟩
    obtain ⟨budget,hit⟩ := (verify_iff _ _).mp ok
    exact ⟨w.toFinset,(List.toFinset_card_le _).trans budget,fun e he =>
      (hit e he).imp List.mem_toFinset.mpr List.mem_toFinset.mpr⟩

theorem compiled_certificate (x : List Column × ℕ) :
    cliqueAccepts (totalCompile x) ↔ ∃ w : List Label, w.Sublist (endpointList (totalCompile x)) ∧
      w.Nodup ∧ verifyCover (totalCompile x,w) = true := by
  rw [← short_certificate,(total_correct x),(total_clique_correct x).2]

private theorem enc_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    (bitEncode (a :: l)).length = 2 * (bitEncode a).length + 1 + (bitEncode l).length := by
  change (delimit (bitEncode a) ++ bitEncode l).length = _
  rw [List.length_append,length_delimit]

private theorem enc_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode (a,b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append,length_delimit]

private theorem sublist_bits {α : Type} [BitstringEncoding α] {a b : List α} (h : a.Sublist b) :
    (bitEncode a).length ≤ (bitEncode b).length := by
  induction h with
  | slnil => rfl
  | cons x _ ih => rw [enc_cons]; omega
  | cons_cons x _ ih => rw [enc_cons,enc_cons]; omega

private theorem endpoint_bits (es : List OutputEdge) :
    (bitEncode (es.flatMap (fun e => [e.1,e.2]))).length ≤ (bitEncode es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,enc_cons,enc_pair]
    omega

/-- There is always a witness whose bit encoding fits in the input's bit length. -/
theorem certificate_bits (z : List OutputEdge × ℕ) :
    Accepts z ↔ ∃ w : List Label, (bitEncode w).length ≤ (bitEncode z).length ∧
      verifyCover (z,w) = true := by
  constructor
  · intro h
    obtain ⟨w,sub,_,hw⟩ := (short_certificate z).mp h
    refine ⟨w,(sublist_bits sub).trans ((endpoint_bits z.1).trans ?_),hw⟩
    obtain ⟨es,b⟩ := z
    rw [enc_pair]
    change (bitEncode es).length ≤ 2*(bitEncode es).length+1+(bitEncode b).length
    omega
  · rintro ⟨w,_,hw⟩
    obtain ⟨budget,hit⟩ := (verify_iff _ _).mp hw
    exact ⟨w.toFinset,(List.toFinset_card_le _).trans budget,fun e he =>
      (hit e he).imp List.mem_toFinset.mpr List.mem_toFinset.mpr⟩

#print axioms verify_time
#print axioms short_certificate
#print axioms compiled_certificate
#print axioms certificate_bits
end CliqueCoverEncoding
