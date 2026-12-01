import Mathlib

/-! Finite sampling bounds for the test quantifier in LeftToSolve's PRG step for P = BPP. -/
namespace SamplerSupport

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]

def support (g : ι → α) : Finset α := Finset.univ.image g

def empirical (g : ι → α) (A : Finset α) : ℚ :=
  ((Finset.univ.filter fun i => g i ∈ A).card : ℚ) / Fintype.card ι

def uniformMass (A : Finset α) : ℚ := (A.card : ℚ) / Fintype.card α

/-- The test accepting exactly the sampled outcomes witnesses the missing uniform mass. -/
theorem support_error [Nonempty ι] [Nonempty α] (g : ι → α) :
    |empirical g (support g) - uniformMass (support g)| =
      1 - ((support g).card : ℚ) / Fintype.card α := by
  have hall : (Finset.univ.filter fun i => g i ∈ support g) = Finset.univ := by
    ext i
    simp [support]
  have hI : (0 : ℚ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hA : (0 : ℚ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hS : ((support g).card : ℚ) ≤ Fintype.card α := by exact_mod_cast Finset.card_le_univ _
  simp only [empirical, uniformMass, hall, Finset.card_univ, div_self (ne_of_gt hI)]
  exact abs_of_nonneg (sub_nonneg.mpr ((div_le_one hA).mpr hS))

/-- A test-independent sampler with strict error below one sixth must cover over five sixths
of all bitstrings, even when it may repeat outcomes. -/
theorem seed_lower_bound {d m : ℕ} (hm : 0 < m) (g : Fin m → Fin d → Bool)
    (fools : ∀ A : Finset (Fin d → Bool), |empirical g A - uniformMass A| < 1/6) :
    5 * 2^d < 6 * (support g).card ∧ 5 * 2^d < 6 * m := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h := fools (support g)
  rw [support_error] at h
  have hc : Fintype.card (Fin d → Bool) = 2^d := by simp
  rw [hc] at h
  have hp : (0 : ℚ) < (2^d : ℕ) := by positivity
  have small : (5/6 : ℚ) < ((support g).card : ℚ) / (2^d : ℕ) := by linarith
  have hmul := (lt_div_iff₀ hp).mp small
  have hnat : 5 * 2^d < 6 * (support g).card := by
    exact_mod_cast (show (5 : ℚ) * (2^d : ℕ) < 6 * (support g).card by linarith)
  have hs : (support g).card ≤ m := by
    simpa only [support, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := g))
  exact ⟨hnat, hnat.trans_le (Nat.mul_le_mul_left 6 hs)⟩

/-- For sampling distinct outcomes uniformly, the support test attains worst-case error.
This upper bound applies to every event, including events meeting only part of the sample. -/
theorem subset_error [Nonempty α] (S A : Finset α) (hS : S.Nonempty) :
    |((S ∩ A).card : ℚ) / S.card - uniformMass A| ≤ 1 - (S.card : ℚ) / Fintype.card α := by
  have hM : (0 : ℚ) < S.card := by exact_mod_cast hS.card_pos
  have hN : (0 : ℚ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hsize : (S.card : ℚ) ≤ Fintype.card α := by exact_mod_cast Finset.card_le_univ S
  have ha : ((S ∩ A).card : ℚ) ≤ S.card := by exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hb : ((S ∩ A).card : ℚ) ≤ A.card := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hu : ((S ∪ A).card : ℚ) ≤ Fintype.card α := by exact_mod_cast Finset.card_le_univ (S ∪ A)
  have hid : ((S ∪ A).card : ℚ) + (S ∩ A).card = S.card + A.card := by
    exact_mod_cast Finset.card_union_add_card_inter S A
  have hrest : (A.card : ℚ) - (S ∩ A).card ≤ Fintype.card α - S.card := by linarith
  have hpos : (0 : ℚ) ≤ (S ∩ A).card := by positivity
  unfold uniformMass
  apply abs_le.mpr
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right hrest hM.le, mul_nonneg hpos (sub_nonneg.mpr hsize)]
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hsize), mul_le_mul_of_nonneg_right hb hM.le]

/-- Sampling a nonempty subset without replacement meets the strict one-sixth
criterion on every event exactly at this cardinality threshold. -/
theorem subset_fools_iff [Nonempty α] (S : Finset α) (hs : S.Nonempty) :
    (∀ A : Finset α, |((S ∩ A).card : ℚ) / S.card - uniformMass A| < 1/6) ↔
      5 * Fintype.card α < 6 * S.card := by
  have hN : (0 : ℚ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hM : (0 : ℚ) < S.card := by exact_mod_cast hs.card_pos
  have equiv : 1 - (S.card : ℚ) / Fintype.card α < 1/6 ↔
      5 * Fintype.card α < 6 * S.card := by
    constructor
    · intro h
      have h' := (lt_div_iff₀ hN).mp (show (5/6 : ℚ) < (S.card : ℚ) / Fintype.card α by linarith)
      exact_mod_cast (show (5 : ℚ) * Fintype.card α < 6 * S.card by linarith)
    · intro h
      have h' : (5 : ℚ) * Fintype.card α < 6 * S.card := by exact_mod_cast h
      have hh := (lt_div_iff₀ hN).mpr (show (5/6 : ℚ) * Fintype.card α < S.card by linarith)
      linarith
  constructor
  · intro h
    have hw := h S
    simp only [Finset.inter_self, div_self (ne_of_gt hM), uniformMass] at hw
    exact equiv.mp (lt_of_le_of_lt (le_abs_self _) hw)
  · intro h A
    exact (subset_error S A hs).trans_lt (equiv.mpr h)

#print axioms subset_fools_iff
#print axioms support_error
#print axioms seed_lower_bound
#print axioms subset_error
end SamplerSupport
