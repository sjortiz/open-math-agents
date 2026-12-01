import Selectors

/-! Growing lists indexed by a logarithmic prefix of the registered random coins. -/

namespace PnpPredictor

open Finset Turing

private theorem suffix_extensions {m t : ℕ} (ht : t ≤ m)
    {f : Word → Word} {pick : Word × Word → Word} {y : Word}
    (stable : ∀ r s : Fin m → Bool,
      (∀ i : Fin t, r (Fin.castLE ht i) = s (Fin.castLE ht i)) →
      r ∈ localHits f pick m y → s ∈ localHits f pick m y)
    (nonempty : (localHits f pick m y).Nonempty) :
    2 ^ (m - t) ≤ (localHits f pick m y).card := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨r, hr⟩ := nonempty
  let p (i : Fin t) : Bool := r (i.castAdd s)
  let C : (Fin s → Bool) → (Fin (t + s) → Bool) := fun suffix => Fin.append p suffix
  have hin (suffix : Fin s → Bool) : C suffix ∈ localHits f pick (t + s) y := by
    apply stable r (C suffix) _ hr
    intro i
    have hi : Fin.castLE ht i = i.castAdd s := Fin.ext rfl
    rw [hi]
    simp only [C, Fin.append_left, p]
  have hinj : Function.Injective C := by
    intro a b he
    funext i
    have hi := congrFun he (i.natAdd t)
    simpa only [C, Fin.append_right] using hi
  have h := card_le_card_of_injOn C (s := univ) (t := localHits f pick (t + s) y)
    (fun x _ => hin x) hinj.injOn
  simpa only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.add_sub_cancel_left] using h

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

#print axioms coin_prefix_lists_negligible
#print axioms log_coin_prefix_lists_negligible

end PnpPredictor
