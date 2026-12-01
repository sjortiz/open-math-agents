import Selectors

/-! Growing lists indexed by a logarithmic prefix of the registered random coins. -/

namespace PnpPredictor

open Finset Turing

/-- Every successful coin prefix has exactly as many extensions as there are suffixes. -/
theorem prefix_hit_count {m t : ℕ} (ht : t ≤ m)
    {f : Word → Word} {pick : Word × Word → Word} {y : Word}
    (stable : ∀ r s : Fin m → Bool,
      (∀ i : Fin t, r (Fin.castLE ht i) = s (Fin.castLE ht i)) →
      r ∈ localHits f pick m y → s ∈ localHits f pick m y) :
    (localHits f pick m y).card =
      ((localHits f pick m y).image (fun r (i : Fin t) => r (Fin.castLE ht i))).card *
        2 ^ (m - t) := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  let H := localHits f pick (t + s) y
  let takeCoin (r : Fin (t + s) → Bool) (i : Fin t) := r (Fin.castLE ht i)
  have hcount := card_eq_sum_card_fiberwise (f := takeCoin) (s := H) (t := H.image takeCoin)
    (fun r hr => mem_image_of_mem _ hr)
  change H.card = (H.image takeCoin).card * 2 ^ (t + s - t)
  rw [hcount, Nat.add_sub_cancel_left]
  trans ∑ _p ∈ H.image takeCoin, 2 ^ s
  · apply sum_congr rfl
    intro p hp
    obtain ⟨r, hr, hpr⟩ := mem_image.mp hp
    let C : (Fin s → Bool) → (Fin (t + s) → Bool) := fun suffix => Fin.append p suffix
    have hprefix (suffix : Fin s → Bool) : takeCoin (C suffix) = p := by
      funext i
      change C suffix (Fin.castLE ht i) = p i
      have hi : Fin.castLE ht i = i.castAdd s := Fin.ext rfl
      rw [hi]
      exact Fin.append_left _ _ _
    have hinj : Function.Injective C := by
      intro a b he
      funext i
      have hi := congrFun he (i.natAdd t)
      simpa only [C, Fin.append_right] using hi
    have hset : H.filter (fun r' => takeCoin r' = p) = univ.image C := by
      ext r'
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨_, hp'⟩
        refine ⟨fun i => r' (i.natAdd t), ?_⟩
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · change Fin.append p _ (j.castAdd s) = _
          rw [Fin.append_left]
          exact (congrFun hp' j).symm
        · exact Fin.append_right _ _ _
      · rintro ⟨suffix, rfl⟩
        refine ⟨stable r (C suffix) (fun i => congrFun (hpr.trans (hprefix suffix).symm) i) hr,
          hprefix suffix⟩
    rw [hset, card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  · simp


private theorem suffix_extensions {m t : ℕ} (ht : t ≤ m)
    {f : Word → Word} {pick : Word × Word → Word} {y : Word}
    (stable : ∀ r s : Fin m → Bool,
      (∀ i : Fin t, r (Fin.castLE ht i) = s (Fin.castLE ht i)) →
      r ∈ localHits f pick m y → s ∈ localHits f pick m y)
    (nonempty : (localHits f pick m y).Nonempty) :
    2 ^ (m - t) ≤ (localHits f pick m y).card := by
  rw [prefix_hit_count ht stable]
  have hpos := (nonempty.image (fun r (i : Fin t) => r (Fin.castLE ht i))).card_pos
  have hone : 1 ≤ ((localHits f pick m y).image
      (fun r (i : Fin t) => r (Fin.castLE ht i))).card := hpos
  simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ (m - t)) hone

/-- An oracle may choose a successful index from a growing list, but its total
hit probability is negligible if the list index is recoverable from a coin prefix
with at most polynomially many assignments. The machine only needs to implement
the indexed selector, and no oracle computability assumption is needed. -/
theorem coin_prefix_lists_negligible {f : Word → Word} (hf : Secure f)
    {pick : Word × Word → Word} (hp : Nonempty (TM2ComputableInPolyTime encodeImageCoins id pick))
    (coins : Polynomial ℕ) (t : ℕ → ℕ) (d k N₀ : ℕ)
    (short : ∀ n : ℕ, N₀ ≤ n → t n ≤ coins.eval n)
    (count : ∀ n : ℕ, N₀ ≤ n → 2 ^ t n ≤ n ^ d)
    (stable : ∀ n (hn : N₀ ≤ n) (y : Word) (r s : Fin (coins.eval n) → Bool),
      (∀ i : Fin (t n), r (Fin.castLE (short n hn) i) = s (Fin.castLE (short n hn) i)) →
      r ∈ localHits f pick (coins.eval n) y → s ∈ localHits f pick (coins.eval n) y) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      hitProbability f (fun y => (localHits f pick (coins.eval n) y).Nonempty) n <
        1 / (n : ℚ) ^ k := by
  apply conditioned_events_negligible hf hp coins _ d k N₀
  intro n hn x hhit
  have hshort := short n hn
  have h := suffix_extensions hshort
    (stable n hn (f (List.ofFn x))) hhit
  calc
    2 ^ coins.eval n = 2 ^ t n * 2 ^ (coins.eval n - t n) := by
      rw [← pow_add, Nat.add_sub_of_le hshort]
    _ ≤ n ^ d * (localHits f pick (coins.eval n) (f (List.ofFn x))).card :=
      Nat.mul_le_mul (count n hn) h

/-- Taking a binary logarithm of the input length gives a concrete polynomial-sized
list of possible indices in the exact experiment with one coin per input symbol. -/
theorem log_coin_prefix_lists_negligible {f : Word → Word} (hf : Secure f)
    {pick : Word × Word → Word} (hp : Nonempty (TM2ComputableInPolyTime encodeImageCoins id pick))
    (k : ℕ)
    (stable : ∀ n (_hn : 1 ≤ n) (y : Word) (r s : Fin n → Bool),
      (∀ i : Fin (Nat.log2 n), r (Fin.castLE (Nat.log2_le_self n) i) =
        s (Fin.castLE (Nat.log2_le_self n) i)) →
      r ∈ localHits f pick n y → s ∈ localHits f pick n y) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      hitProbability f (fun y => (localHits f pick n y).Nonempty) n < 1 / (n : ℚ) ^ k := by
  let short (n : ℕ) (_ : 1 ≤ n) : Nat.log2 n ≤ (Polynomial.X : Polynomial ℕ).eval n := by
    simpa only [Polynomial.eval_X] using Nat.log2_le_self n
  have hcount (n : ℕ) (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n ^ 1 := by
    rw [pow_one]
    exact (Nat.le_log2 (by omega)).mp le_rfl
  let prefixStable (m t : ℕ) (y : Word) : Prop :=
    ∀ (ht : t ≤ m) (r s : Fin m → Bool),
      (∀ i : Fin t, r (Fin.castLE ht i) = s (Fin.castLE ht i)) →
      r ∈ localHits f pick m y → s ∈ localHits f pick m y
  have hstable (n : ℕ) (hn : 1 ≤ n) (y : Word) :
      prefixStable ((Polynomial.X : Polynomial ℕ).eval n) (Nat.log2 n) y := by
    rw [Polynomial.eval_X]
    intro ht
    exact stable n hn y
  obtain ⟨N, hN, hs⟩ := coin_prefix_lists_negligible hf hp Polynomial.X Nat.log2 1 k 1
    short hcount (fun n hn y => hstable n hn y (short n hn))
  refine ⟨N, hN, fun n hn => ?_⟩
  have hh := hs n hn
  rw [Polynomial.eval_X] at hh
  exact hh

#print axioms prefix_hit_count
#print axioms coin_prefix_lists_negligible
#print axioms log_coin_prefix_lists_negligible

end PnpPredictor
