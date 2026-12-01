import Predictors

/-! Conditioning a polynomial-time selector on the outputs where a list succeeds. -/

namespace PnpPredictor

open Finset Turing
open BoundedWitnessReduction.TM2Composition (compComputable)

/-- Convert a predictor that consumes a framed image and coin list to the registered experiment. -/
noncomputable def compileSelector {pick : Word × Word → Word}
    (h : TM2ComputableInPolyTime encodeImageCoins id pick) :
    TM2ComputableInPolyTime inputCode id (pick ∘ readImageCoins) :=
  compComputable imageCoinsMachine h

def localHits (f : Word → Word) (pick : Word × Word → Word) (m : ℕ) (y : Word) :
    Finset (Fin m → Bool) :=
  univ.filter fun r => f (pick (y, List.ofFn r)) = y

def jointHits (f : Word → Word) (pick : Word × Word → Word) (n m : ℕ) :
    Finset ((Fin n → Bool) × (Fin m → Bool)) :=
  univ.filter fun z =>
    let y := f (List.ofFn z.1)
    f (pick (y, List.ofFn z.2)) = y

def jointProbability (f : Word → Word) (pick : Word × Word → Word) (n m : ℕ) : ℚ :=
  ((jointHits f pick n m).card : ℚ) / (2 : ℚ) ^ (n + m)

private theorem joint_count (f : Word → Word) (pick : Word × Word → Word) (n m : ℕ) :
    (jointHits f pick n m).card =
      ∑ x : Fin n → Bool, (localHits f pick m (f (List.ofFn x))).card := by
  classical
  have h := card_eq_sum_card_fiberwise (f := Prod.fst) (s := jointHits f pick n m)
    (t := univ) (fun x _ => mem_univ x.1)
  rw [h]
  apply sum_congr rfl
  intro x _
  have heq : (jointHits f pick n m).filter (fun z => z.1 = x) =
      {x} ×ˢ localHits f pick m (f (List.ofFn x)) := by
    ext z
    simp only [jointHits, localHits, mem_filter, mem_univ, true_and, mem_product, mem_singleton]
    constructor
    · rintro ⟨hz, hx⟩
      exact ⟨hx, hx ▸ hz⟩
    · rintro ⟨hx, hz⟩
      exact ⟨hx.symm ▸ hz, hx⟩
  rw [heq, card_product, card_singleton, one_mul]

theorem selector_negligible {f : Word → Word} (hf : Secure f)
    {pick : Word × Word → Word}
    (hp : Nonempty (TM2ComputableInPolyTime encodeImageCoins id pick)) (coins : Polynomial ℕ) (k : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      jointProbability f pick n (coins.eval n) < 1 / (n : ℚ) ^ k := by
  obtain ⟨m⟩ := hp
  exact hf _ coins ⟨compileSelector m⟩ k

/-- If every output in an event supplies at least a `1/L` share of successful
coin assignments, the event's mass is at most `L` times the selector's success probability.
This does not require deciding the event by a machine. -/
theorem event_mass_le_selector (f : Word → Word) (pick : Word × Word → Word)
    (P : Word → Prop) (n m L : ℕ)
    (coverage : ∀ x : Fin n → Bool, P (f (List.ofFn x)) →
      2 ^ m ≤ L * (localHits f pick m (f (List.ofFn x))).card) :
    hitProbability f P n ≤ (L : ℚ) * jointProbability f pick n m := by
  classical
  unfold hitProbability jointProbability
  rw [← mul_div_assoc]
  let A := univ.filter fun x : Fin n → Bool => P (f (List.ofFn x))
  change (A.card : ℚ) / (2 : ℚ) ^ n ≤ (L : ℚ) * ((jointHits f pick n m).card : ℚ) /
    (2 : ℚ) ^ (n + m)
  have hcount : A.card * 2 ^ m ≤ L * (jointHits f pick n m).card := by
    rw [joint_count, mul_sum]
    calc
      _ = ∑ _x ∈ A, 2 ^ m := by simp
      _ ≤ ∑ x ∈ A, L * (localHits f pick m (f (List.ofFn x))).card := by
        exact sum_le_sum (fun x hx => coverage x (mem_filter.mp hx).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x hx h => Nat.zero_le _)
  have hh : (A.card : ℚ) * (2 : ℚ) ^ m ≤ (L : ℚ) * ((jointHits f pick n m).card : ℚ) := by
    exact_mod_cast hcount
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℚ) ^ (n + m))).mpr
  rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ n ≠ 0)]
  exact hh

/-- Events covered by a polynomially small loss of a verified selector are negligible,
even when the event or the oracle defining the event varies arbitrarily with input length. -/
theorem conditioned_events_negligible {f : Word → Word} (hf : Secure f)
    {pick : Word × Word → Word} (hp : Nonempty (TM2ComputableInPolyTime encodeImageCoins id pick))
    (coins : Polynomial ℕ) (P : ℕ → Word → Prop) (d k N₀ : ℕ)
    (coverage : ∀ n : ℕ, N₀ ≤ n → ∀ x : Fin n → Bool, P n (f (List.ofFn x)) →
      2 ^ coins.eval n ≤ n ^ d * (localHits f pick (coins.eval n) (f (List.ofFn x))).card) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → hitProbability f (P n) n < 1 / (n : ℚ) ^ k := by
  obtain ⟨N, hN, hs⟩ := selector_negligible hf hp coins (k + d)
  refine ⟨max N N₀, hN.trans_le (le_max_left _ _), fun n hn => ?_⟩
  have hnN := (le_max_left N N₀).trans hn
  have hp' : (0 : ℚ) < n := by exact_mod_cast hN.trans_le hnN
  have h := event_mass_le_selector f pick (P n) n (coins.eval n) (n ^ d)
    (coverage n ((le_max_right N N₀).trans hn))
  rw [Nat.cast_pow] at h
  have heq : (n : ℚ) ^ d * (1 / (n : ℚ) ^ (k + d)) = 1 / (n : ℚ) ^ k := by
    rw [pow_add]
    field_simp
  rw [← heq]
  exact h.trans_lt (mul_lt_mul_of_pos_left (hs n hnN) (pow_pos hp' d))

#print axioms compileSelector
#print axioms conditioned_events_negligible

end PnpPredictor
