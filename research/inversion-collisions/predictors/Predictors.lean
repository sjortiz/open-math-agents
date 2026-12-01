import ImageMachine
import TM2Composition

/-! Deterministic predictor lists and bounded periods in the registered one-way experiment. -/

namespace PnpPredictor

open Finset Turing
open BoundedWitnessReduction.TM2Composition (compComputable)

/-- H1's security quantifier at a fixed function and the registered input encoding. -/
def Secure (f : Word → Word) : Prop :=
  ∀ (invert : Arg → Word) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime inputCode id invert) →
    ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      (((univ.filter fun sample : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
        let y := f (List.ofFn sample.1)
        f (invert (n, y, List.ofFn sample.2)) = y).card : ℚ)) /
        (2 : ℚ) ^ (n + coins.eval n) < 1 / (n : ℚ) ^ k

noncomputable def hitProbability (f : Word → Word) (P : Word → Prop) (n : ℕ) : ℚ := by
  classical
  exact (((univ.filter fun x : Fin n → Bool => P (f (List.ofFn x))).card : ℚ)) / (2 : ℚ) ^ n

/-- Compile any raw-bitstring polynomial-time predictor to the catalogue's
unary-length, image, and coin input. The machine runs on arbitrary field lengths. -/
noncomputable def compilePredictor {g : Word → Word}
    (hg : TM2ComputableInPolyTime id id g) :
    TM2ComputableInPolyTime inputCode id (g ∘ readImage) :=
  compComputable imageMachine hg

theorem predictor_hit_negligible {f g : Word → Word} (hf : Secure f)
    (hg : Nonempty (TM2ComputableInPolyTime id id g)) (k : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      hitProbability f (fun y => f (g y) = y) n < 1 / (n : ℚ) ^ k := by
  obtain ⟨mg⟩ := hg
  obtain ⟨N, hN, hs⟩ := hf (g ∘ readImage) 0 ⟨compilePredictor mg⟩ k
  refine ⟨N, hN, fun n hn => ?_⟩
  have hh := hs n hn
  generalize heval : (0 : Polynomial ℕ).eval n = m at hh
  have hm : m = 0 := heval.symm.trans Polynomial.eval_zero
  clear heval
  subst m
  have hprod :
      (univ.filter fun sample : (Fin n → Bool) × (Fin 0 → Bool) =>
        f (g (f (List.ofFn sample.1))) = f (List.ofFn sample.1)) =
      (univ.filter (fun x : Fin n → Bool => f (g (f (List.ofFn x))) = f (List.ofFn x))) ×ˢ univ := by
    ext sample
    simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
  change (((univ.filter fun sample : (Fin n → Bool) × (Fin 0 → Bool) =>
    f (g (f (List.ofFn sample.1))) = f (List.ofFn sample.1)).card : ℚ)) /
    (2 : ℚ) ^ (n + 0) < 1 / (n : ℚ) ^ k at hh
  rw [hprod, card_product, card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, mul_one,
    Nat.add_zero] at hh
  · have heq : (univ.filter fun x : Fin n → Bool => f (g (f (List.ofFn x))) = f (List.ofFn x)) =
        @Finset.filter (Fin n → Bool) (fun x => f (g (f (List.ofFn x))) = f (List.ofFn x))
          (Classical.decPred _) univ := by
      ext x
      simp only [mem_filter]
    unfold hitProbability
    rw [← heq]
    exact hh

private theorem hitProbability_congr (f : Word → Word) (P Q : Word → Prop)
    (n : ℕ) (h : ∀ y, P y ↔ Q y) :
    hitProbability f P n = hitProbability f Q n := by
  classical
  unfold hitProbability
  congr 1
  apply congrArg (fun S : Finset (Fin n → Bool) => (S.card : ℚ))
  apply Finset.filter_congr
  intro x _
  exact h _

private theorem union_bound {ι : Type*} [Fintype ι] (f : Word → Word) (P : ι → Word → Prop)
    (n : ℕ) :
    hitProbability f (fun y => ∃ i, P i y) n ≤ ∑ i, hitProbability f (P i) n := by
  classical
  let hits (i : ι) := univ.filter (fun x : Fin n → Bool => P i (f (List.ofFn x)))
  have hsets : (univ.filter fun x : Fin n → Bool => ∃ i, P i (f (List.ofFn x))) =
      (univ : Finset ι).biUnion hits := by
    ext x
    simp [hits]
  have hp : 0 ≤ (2 : ℚ) ^ n := by positivity
  simp only [hitProbability, hsets, ← sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (card_biUnion_le (s := univ) (t := hits))) hp

/-- A fixed finite collection of raw-bitstring polynomial-time predictors has
negligible probability of containing any successful preimage, even if the
choice among its predictions is made by an unrestricted oracle. -/
theorem finite_predictor_list_negligible {ι : Type*} [Fintype ι] (pred : ι → Word → Word)
    {f : Word → Word} (hf : Secure f)
    (hg : ∀ i, Nonempty (TM2ComputableInPolyTime id id (pred i))) (k : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      hitProbability f (fun y => ∃ i, f (pred i y) = y) n < 1 / (n : ℚ) ^ k := by
  classical
  choose N hN hs using fun i => predictor_hit_negligible hf (hg i) (k + 1)
  let M := max ((univ : Finset ι).sup N) (Fintype.card ι + 1)
  have hM : 0 < M := Nat.zero_lt_succ _ |>.trans_le (le_max_right _ _)
  refine ⟨M, hM, fun n hn => ?_⟩
  have hc : (Fintype.card ι : ℚ) < (n : ℚ) := by
    have hnat : Fintype.card ι < n := ((le_max_right _ _).trans hn)
    exact_mod_cast hnat
  have hp : 0 < (n : ℚ) := by exact_mod_cast hM.trans_le hn
  calc
    _ ≤ ∑ i, hitProbability f (fun y => f (pred i y) = y) n :=
      union_bound f (fun i y => f (pred i y) = y) n
    _ ≤ ∑ _i : ι, (1 / (n : ℚ) ^ (k + 1)) := by
      apply sum_le_sum
      intro i _
      have hi : N i ≤ n := (le_sup (mem_univ i)).trans ((le_max_left _ _).trans hn)
      exact (hs i n hi).le
    _ = (Fintype.card ι : ℚ) * (1 / (n : ℚ) ^ (k + 1)) := by simp
    _ < 1 / (n : ℚ) ^ k := by
      have heq : (n : ℚ) * (1 / (n : ℚ) ^ (k + 1)) = 1 / (n : ℚ) ^ k := by
        rw [pow_succ]
        field_simp
      rw [← heq]
      exact mul_lt_mul_of_pos_right hc (by positivity)

/-- A polynomial-time implementation of every fixed iterate of a raw-bitstring function. -/
noncomputable def iterateMachine {f : Word → Word}
    (hf : TM2ComputableInPolyTime id id f) (j : ℕ) :
    TM2ComputableInPolyTime id id (f^[j]) := by
  induction j with
  | zero => exact idComputableInPolyTime id
  | succ j ih =>
    rw [Function.iterate_succ']
    exact compComputable ih hf

/-- For every fixed M, the probability that an output belongs to a cycle
of period between 1 and M is negligible. Neither injectivity nor length preservation is needed. -/
theorem bounded_periods_negligible {f : Word → Word} (hf : Secure f)
    (hpoly : Nonempty (TM2ComputableInPolyTime id id f)) (M k : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      hitProbability f (fun y => ∃ j : Fin M, f^[j.val + 1] y = y) n < 1 / (n : ℚ) ^ k := by
  classical
  obtain ⟨mf⟩ := hpoly
  let pred (j : Fin M) := f^[j.val]
  obtain ⟨N, hN, hs⟩ := finite_predictor_list_negligible pred hf
    (fun j => ⟨iterateMachine mf j.val⟩) k
  refine ⟨N, hN, fun n hn => ?_⟩
  rw [hitProbability_congr f _ (fun y => ∃ j : Fin M, f (pred j y) = y) n]
  · exact hs n hn
  · intro y
    simp only [pred, Function.iterate_succ_apply']

/-- Idempotence yields a deterministic inverter from the image alone. -/
theorem idempotent_not_secure {f : Word → Word} (h : ∀ x, f (f x) = f x) :
    ¬ Secure f := by
  classical
  intro hsec
  obtain ⟨N, _, hs⟩ := predictor_hit_negligible hsec ⟨idComputableInPolyTime id⟩ 0
  have hhit := hs N le_rfl
  unfold hitProbability at hhit
  simp only [id_eq] at hhit
  have hp : (2 : ℚ) ^ N ≠ 0 := by positivity
  simp [h, hp] at hhit

/-- R4.H1 witnesses cannot have non-negligible mass on bounded-period points of their own range. -/
theorem registered_bounded_periods (h : OMA.R_ComplexityTheory_P_ne_NP_R4.H1) :
    ∃ f : Word → Word, Nonempty (TM2ComputableInPolyTime id id f) ∧ Secure f ∧
      ∀ M k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        hitProbability f (fun y => ∃ j : Fin M, f^[j.val + 1] y = y) n < 1 / (n : ℚ) ^ k := by
  obtain ⟨f, hpoly, hsec⟩ := h
  exact ⟨f, hpoly, hsec, bounded_periods_negligible hsec hpoly⟩

#print axioms compilePredictor
#print axioms finite_predictor_list_negligible
#print axioms registered_bounded_periods
#print axioms idempotent_not_secure

end PnpPredictor
