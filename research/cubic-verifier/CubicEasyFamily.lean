import CubicBridgeWitness
import CubicVerifierTime
import Mathlib.Combinatorics.SimpleGraph.Sum

/-! An unbounded polynomial-time recognizable subset of the cubic proof language. -/

namespace CubicEasyFamily

open SimpleGraph Computability ComplexityTheory PolyTimeSqrtH4Proof
open CubicColorCertificate
open CubicBridgeWitness (graph)

private def bit (w : List Bool) (u v : ℕ) : Bool :=
  (w.drop (order w + 1))[v + order w * u]?.getD false

private theorem bit_time (u v : ℕ) : IsPolyTime (fun w => bit w u v) := by
  unfold bit
  exact isPolyTime_comp
    (isPolyTime_pair CubicVerifierMachine.matrix_time
      (isPolyTime_comp (isPolyTime_pair (isPolyTime_const v)
        (isPolyTime_comp (isPolyTime_pair CubicVerifierMachine.order_time
          (isPolyTime_const u)) isPolyTime_mulNat)) isPolyTime_addNat))
    CubicVerifierIndex.lookup_time

private theorem and_time {f g : List Bool → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun w => f w && g w) := by
  have heq : (fun w => if f w then g w else false) = (fun w => f w && g w) := by
    funext w
    cases f w <;> rfl
  exact heq ▸ isPolyTime_ite hf hg (isPolyTime_const false)

private theorem all_time {α : Type} (xs : List α) (f : α → List Bool → Bool)
    (h : ∀ a, IsPolyTime (f a)) : IsPolyTime (fun w => xs.all fun a => f a w) := by
  induction xs with
  | nil => exact isPolyTime_const true
  | cons a xs hi => exact and_time (h a) hi

private def bridgeAt (w : List Bool) : Bool :=
  (List.finRange 10).all fun u => (List.finRange 10).all fun v =>
    if graph.Adj u v then bit w u.val v.val else true

/-- The checker requires a valid cubic encoding containing the fixed bridge
graph on the first ten vertices. -/
def recognize (w : List Bool) : Bool :=
  valid w && (decide (10 ≤ order w) && bridgeAt w)

theorem recognize_time : IsPolyTime recognize := by
  have hsize := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (10 : ℕ))
    CubicVerifierMachine.order_time) isPolyTime_leNat
  have hbridge : IsPolyTime bridgeAt := by
    unfold bridgeAt
    apply all_time
    intro u
    apply all_time
    intro v
    by_cases h : graph.Adj u v
    · simpa only [if_pos h] using bit_time u.val v.val
    · simpa only [if_neg h] using (isPolyTime_const (α := List Bool) true)
  exact and_time CubicVerifierTime.valid_time (and_time hsize hbridge)

private theorem bridgeAt_spec (w : List Bool) :
    bridgeAt w = true ↔ ∀ u v : Fin 10, graph.Adj u v → bit w u.val v.val = true := by
  simp [bridgeAt, List.all_eq_true, or_iff_not_imp_left]

private def embedFirst (n : ℕ) (h : 10 ≤ n) (v : Fin 10) : Fin n :=
  ⟨v.val, lt_of_lt_of_le v.isLt h⟩

private theorem prefix_inj (n : ℕ) (h : 10 ≤ n) : Function.Injective (embedFirst n h) :=
  fun _ _ e => Fin.ext (congrArg (fun i : Fin n => i.val) e)

private theorem order_encode {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    order (CubicProofLanguage.encode G) = n := by
  generalize (List.ofFn fun k : Fin (n*n) =>
    let uv := finProdFinEquiv.symm k
    decide (G.Adj uv.1 uv.2)) = bits
  change order (List.replicate n true ++ false :: _) = n
  have aux (m : ℕ) (bs : List Bool) : order (List.replicate m true ++ false :: bs) = m := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, order, ih]
  exact aux _ _

private theorem bit_encode {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) : bit (CubicProofLanguage.encode G) u.val v.val = decide (G.Adj u v) := by
  unfold bit
  rw [order_encode]
  have hi : (finProdFinEquiv (u,v)).val = v.val + n*u.val := rfl
  rw [← hi]
  let idx := finProdFinEquiv (u,v)
  change ((CubicProofLanguage.encode G).drop (n + 1))[idx.val]?.getD false = _
  have hget (f : Fin (n*n) → Bool) : (List.ofFn f)[idx.val]?.getD false = f idx := by
    simp [idx.isLt]
  simp only [CubicProofLanguage.encode, List.drop_append, List.length_replicate,
    show n + 1 - n = 1 by omega, List.drop_replicate, show n - (n + 1) = 0 by omega,
    List.replicate_zero, List.nil_append, List.drop_succ_cons, List.drop_zero, hget,
    idx, Equiv.symm_apply_apply]

private theorem valid_representation (w : List Bool) (h : valid w = true) :
    ∃ (G : SimpleGraph (Fin (order w))) (d : DecidableRel G.Adj),
      letI := d
      CubicProofLanguage.encode G = w ∧ BergeFulkersonConjecture.IsCubic G := by
  let n := order w
  let m := w.drop (n + 1)
  change decide (w.take (n + 1) = List.replicate n true ++ [false] ∧ m.length = n*n ∧
      (∀ v : Fin n, bit w v.val v.val = false) ∧
      (∀ u v : Fin n, bit w u.val v.val = bit w v.val u.val) ∧
      ∀ v : Fin n, (Finset.univ.filter fun u : Fin n => bit w v.val u.val = true).card = 3)
      = true at h
  rw [decide_eq_true_eq] at h
  obtain ⟨htake, hlen, hloop, hsym, hdeg⟩ := h
  let G : SimpleGraph (Fin n) := {
    Adj := fun u v => bit w u.val v.val = true
    symm := ⟨fun u v huv => (hsym u v).symm.trans huv⟩
    loopless := ⟨fun u huu => Bool.false_ne_true ((hloop u).symm.trans huu)⟩ }
  refine ⟨G, fun _ _ => inferInstanceAs (Decidable (_ = true)), ?_, ?_⟩
  · have hadj (k : Fin (n*n)) :
        (let uv := finProdFinEquiv.symm k; decide (G.Adj uv.1 uv.2)) =
          m[k.val]?.getD false := by
      let uv := finProdFinEquiv.symm k
      have hidx : (finProdFinEquiv (uv.1, uv.2) : Fin (n*n)) = k :=
        Equiv.apply_symm_apply _ _
      change decide (m[(finProdFinEquiv (uv.1, uv.2)).val]?.getD false = true) = _
      rw [hidx]
      cases m[k.val]?.getD false <;> rfl
    have hbits : List.ofFn (fun k : Fin (n*n) => m[k.val]?.getD false) = m := by
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using hlen.symm
      · intro i _ hi
        simp [hi]
    unfold CubicProofLanguage.encode
    simp_rw [hadj]
    rw [hbits]
    rw [← List.singleton_append, ← List.append_assoc]
    change (List.replicate n true ++ [false]) ++ m = w
    rw [← htake]
    exact List.take_append_drop _ _
  · intro v
    rw [← card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    exact hdeg v

/-- Every recognized word belongs to the exact cubic language. -/
theorem recognize_sound (w : List Bool) (h : recognize w = true) :
    CubicProofLanguage.language w = true := by
  simp only [recognize, Bool.and_eq_true, decide_eq_true_eq, bridgeAt_spec] at h
  obtain ⟨G, inst, henc, hG⟩ := valid_representation w h.1
  let adj : DecidableRel G.Adj := inst
  have hn := h.2.1
  let E : graph.Copy G := {
    toHom := {
      toFun := embedFirst (order w) hn
      map_rel' := by
        intro u v hadj
        have hb := h.2.2 u v hadj
        have ht := bit_encode G (embedFirst _ hn u) (embedFirst _ hn v)
        have hh : bit (CubicProofLanguage.encode G) u.val v.val = true := by rwa [henc]
        exact decide_eq_true_eq.mp (ht.symm.trans hh) }
    injective' := prefix_inj _ hn }
  rw [← henc]
  apply (CubicProofLanguage.language_spec _).mpr
  apply (CubicProofLanguage.accepts_encode_iff G).mpr
  refine ⟨hG, fun hc => CubicBridgeWitness.not_three_edge_colorable ?_⟩
  obtain ⟨col⟩ := hc
  exact ⟨col.comp E.toLineGraphEmbedding.toHom⟩

private instance sumAdjDec {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G.sum H).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v))
  | .inr u, .inr v => inferInstanceAs (Decidable (H.Adj u v))
  | .inl _, .inr _ => isFalse (by simp)
  | .inr _, .inl _ => isFalse (by simp)

private theorem degree_sum_inl {α β : Type} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (v : α) :
    (G.sum H).degree (Sum.inl v) = G.degree v := by
  have eq : (G.sum H).neighborFinset (Sum.inl v) =
      (G.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext w
    cases w <;> simp [Finset.mem_map]
  rw [← card_neighborFinset_eq_degree, eq, Finset.card_map, card_neighborFinset_eq_degree]

private theorem degree_sum_inr {α β : Type} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (v : β) :
    (G.sum H).degree (Sum.inr v) = H.degree v := by
  have eq : (G.sum H).neighborFinset (Sum.inr v) =
      (H.neighborFinset v).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext w
    cases w <;> simp [Finset.mem_map]
  rw [← card_neighborFinset_eq_degree, eq, Finset.card_map, card_neighborFinset_eq_degree]

def orderOfFamily : ℕ → ℕ
  | 0 => 10
  | k+1 => orderOfFamily k + 4

theorem orderOfFamily_eq (k : ℕ) : orderOfFamily k = 10 + 4*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [orderOfFamily, ih]; omega

/-- Append a disjoint copy of the complete graph on four vertices at each step. -/
def family : (k : ℕ) → SimpleGraph (Fin (orderOfFamily k))
  | 0 => graph
  | k+1 => ((family k).sum (⊤ : SimpleGraph (Fin 4))).comap finSumFinEquiv.symm

instance familyAdjDec : ∀ k, DecidableRel (family k).Adj
  | 0 => inferInstanceAs (DecidableRel graph.Adj)
  | k+1 => fun u v => by
    letI := familyAdjDec k
    change Decidable (((family k).sum (⊤ : SimpleGraph (Fin 4))).Adj
      (finSumFinEquiv.symm u) (finSumFinEquiv.symm v))
    exact sumAdjDec (family k) ⊤ _ _

private theorem degree_instance_eq {α : Type} (G : SimpleGraph α) (v : α)
    (x y : Fintype (G.neighborSet v)) : @SimpleGraph.degree α G v x =
      @SimpleGraph.degree α G v y := by
  rw [Subsingleton.elim x y]

theorem family_cubic (k : ℕ) : ∀ v, (family k).degree v = 3 := by
  induction k with
  | zero => exact CubicBridgeWitness.cubic
  | succ k ih =>
    intro v
    let iso : family (k+1) ≃g (family k).sum (⊤ : SimpleGraph (Fin 4)) :=
      SimpleGraph.Iso.comap finSumFinEquiv.symm _
    have heq := iso.degree_eq v
    change ((family k).sum (⊤ : SimpleGraph (Fin 4))).degree (finSumFinEquiv.symm v) =
      (family (k+1)).degree v at heq
    rw [← heq]
    cases (finSumFinEquiv.symm v : Fin (orderOfFamily k) ⊕ Fin 4) with
    | inl u =>
      convert (degree_sum_inl (family k) (⊤ : SimpleGraph (Fin 4)) u).trans (ih u) using 1
      exact degree_instance_eq _ _ _ _
    | inr u =>
      have hK : (⊤ : SimpleGraph (Fin 4)).degree u = 3 := by simp
      convert (degree_sum_inr (family k) (⊤ : SimpleGraph (Fin 4)) u).trans hK using 1
      exact degree_instance_eq _ _ _ _

private theorem family_contains_prefix (k : ℕ) (u v : Fin 10) (hadj : graph.Adj u v) :
    (family k).Adj (embedFirst _ (by rw [orderOfFamily_eq]; omega) u)
      (embedFirst _ (by rw [orderOfFamily_eq]; omega) v) := by
  induction k with
  | zero => exact hadj
  | succ k ih =>
    have same (w : Fin 10) : embedFirst (orderOfFamily (k+1)) (by rw [orderOfFamily_eq]; omega) w =
        finSumFinEquiv (Sum.inl (embedFirst (orderOfFamily k)
          (by rw [orderOfFamily_eq]; omega) w) : Fin (orderOfFamily k) ⊕ Fin 4) := by
      apply Fin.ext
      rfl
    rw [same u, same v]
    change ((family k).sum (⊤ : SimpleGraph (Fin 4))).Adj
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl _)))
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl _)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact ih

def familyWord (k : ℕ) : List Bool := CubicProofLanguage.encode (family k)

theorem family_recognized (k : ℕ) : recognize (familyWord k) = true := by
  simp only [recognize, familyWord, Bool.and_eq_true, decide_eq_true_eq, order_encode,
    bridgeAt_spec, valid_encode_iff]
  refine ⟨family_cubic k, by rw [orderOfFamily_eq]; omega, ?_⟩
  intro u v h
  exact (bit_encode (family k) (embedFirst _ (by rw [orderOfFamily_eq]; omega) u)
    (embedFirst _ (by rw [orderOfFamily_eq]; omega) v)).trans
    (decide_eq_true (family_contains_prefix k u v h))

theorem unbounded (N : ℕ) : ∃ w, N < w.length ∧ recognize w = true ∧
    CubicProofLanguage.language w = true := by
  refine ⟨familyWord N, ?_, family_recognized N, recognize_sound _ (family_recognized N)⟩
  rw [familyWord, CubicProofLanguage.encode_length]
  have h := orderOfFamily_eq N
  omega

#print axioms recognize_time
#print axioms recognize_sound
#print axioms unbounded

end CubicEasyFamily
