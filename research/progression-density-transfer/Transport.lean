import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2_H2_R1
import OAI.Combinatorics.Progressions.Model

/-!
# The published Erdős density estimates imply the registered cyclic bound

The integer lift preserves cardinality and transports a nonconstant progression
to the cyclic group. Each of the two original quantitative bounds eventually
implies the logarithm-squared denominator required here.
-/

namespace Erdos142Transport

open Filter Real OAI.Erdos3
open scoped Topology Asymptotics

/-- Integer lifts run from 1 through p, with no duplicated residues. -/
def liftEmbedding (p : ℕ) [NeZero p] : ZMod p ↪ ℕ where
  toFun z := z.val + 1
  inj' := by
    intro a b h
    have he : a.val = b.val := by
      have : a.val + 1 = b.val + 1 := h
      omega
    apply (ZMod.val_injective p) he

theorem lifted_subset (p : ℕ) [NeZero p] (E : Finset (ZMod p)) :
    E.map (liftEmbedding p) ⊆ Finset.Icc 1 p := by
  intro x hx
  obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx
  apply Finset.mem_Icc.mpr
  change 1 ≤ z.val + 1 ∧ z.val + 1 ≤ p
  have hh := ZMod.val_lt z
  omega

theorem lifted_APFree {p k : ℕ} [NeZero p] (hk : 2 ≤ k) (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧
      ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    APFree (E.map (liftEmbedding p) : Set ℕ) k := by
  rintro ⟨a, d, hd, hmem⟩
  have ha := Finset.mem_Icc.mp
    (lifted_subset p E (show a ∈ E.map (liftEmbedding p) by simpa using hmem 0 (by omega)))
  have had := Finset.mem_Icc.mp
    (lifted_subset p E (show a + d ∈ E.map (liftEmbedding p) by simpa using hmem 1 (by omega)))
  have hdp : d < p := by omega
  have hdmod : (d : ZMod p) ≠ 0 := by
    intro h
    have hz := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdp, ZMod.val_zero] at hz
    omega
  refine hfree ⟨(a : ZMod p) - 1, (d : ZMod p), hdmod, ?_⟩
  intro i hi
  obtain ⟨z, hz, hval⟩ := Finset.mem_map.mp (hmem i hi)
  change z.val + 1 = a + i * d at hval
  have he := congrArg (fun x : ℕ => (x : ZMod p)) hval
  push_cast at he
  rw [ZMod.natCast_val, ZMod.cast_id] at he
  have hz' : (a : ZMod p) - 1 + (i : ZMod p) * (d : ZMod p) = z := by
    linear_combination -he
  exact hz' ▸ hz

/-- The integral comparison does not need primality or the two marked elements. -/
theorem card_le_extremal {p k : ℕ} [NeZero p] (hk : 2 ≤ k) (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧
      ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ extremalNumber k p := by
  classical
  rw [← Finset.card_map (f := liftEmbedding p)]
  unfold extremalNumber
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (lifted_subset p E),
      lifted_APFree hk E hfree⟩)

theorem exp_neg_two_log {x : ℝ} (hx : 0 < x) :
    exp (-2 * log x) = 1 / x ^ (2 : ℕ) := by
  rw [show -2 * log x = -((2 : ℕ) * log x) by norm_num, exp_neg, exp_nat_mul, exp_log hx, one_div]

theorem paper_decay {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      exp (-c * (log (n : ℝ)) ^ ε) ≤ 1 / (log (n : ℝ)) ^ (2 : ℕ) := by
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_atTop hε).bound (show 0 < c / 2 by positivity)
  filter_upwards [hlog.eventually (eventually_ge_atTop (1 : ℝ)), hlog.eventually hsmall]
    with n hn hb
  have hx : 0 < log (n : ℝ) := lt_of_lt_of_le zero_lt_one hn
  change ‖log (log (n : ℝ))‖ ≤ c / 2 * ‖(log (n : ℝ)) ^ ε‖ at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hn),
    abs_of_nonneg (rpow_nonneg hx.le _)] at hb
  rw [← exp_neg_two_log hx]
  apply exp_le_exp.mpr
  linarith

theorem lean_decay {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      exp (-c * (log (log (n : ℝ))) ^ (1 + η)) ≤ 1 / (log (n : ℝ)) ^ (2 : ℕ) := by
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ => log (log (n : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp hlog
  have hpow := (tendsto_rpow_atTop hη).comp hloglog
  filter_upwards [hlog.eventually (eventually_ge_atTop (1 : ℝ)),
    hloglog.eventually (eventually_ge_atTop (0 : ℝ)),
    hpow.eventually (eventually_ge_atTop (2 / c))]
    with n hn ht hp
  have hx : 0 < log (n : ℝ) := lt_of_lt_of_le zero_lt_one hn
  have hcp : 2 ≤ c * (log (log (n : ℝ))) ^ η := by
    calc
      2 ≤ (log (log (n : ℝ))) ^ η * c := (div_le_iff₀ hc).mp hp
      _ = _ := mul_comm _ _
  rw [← exp_neg_two_log hx]
  apply exp_le_exp.mpr
  rw [rpow_add' ht (ne_of_gt (by positivity : 0 < 1 + η)), rpow_one]
  have hmul := mul_le_mul_of_nonneg_right hcp ht
  nlinarith

/-- Theorem 1.1 in the manuscript, expressed with its own interval extremum. -/
def PaperQuantitativeDensity : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ N : ℕ, 2 ≤ N →
      (extremalNumber k N : ℝ) ≤ C * N * exp (-c * (log (N : ℝ)) ^ ε)

theorem registered_of_interval_log_square
    (hb : ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      (extremalNumber k N : ℝ) ≤ C * N / (log (N : ℝ)) ^ (2 : ℕ)) :
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2_H2_R1.H2 := by
  intro K
  let k := max 3 K
  have hk : 3 ≤ k := le_max_left 3 K
  obtain ⟨C, hC⟩ := hb k hk
  refine ⟨k, le_max_right 3 K, 1 / 2, C, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 3, hC] with p hp hbound hprime E _ _ hfree
  have : NeZero p := ⟨by omega⟩
  have hcard : (E.card : ℝ) ≤ (extremalNumber k p : ℝ) :=
    by exact_mod_cast card_le_extremal (by omega : 2 ≤ k) E hfree
  have ht : 1 + 2 * (1 / 2 : ℝ) = (2 : ℕ) := by norm_num
  rw [ht, Real.rpow_natCast]
  exact hcard.trans hbound

theorem of_paper (h : PaperQuantitativeDensity) :
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2_H2_R1.H2 := by
  apply registered_of_interval_log_square
  intro k hk
  obtain ⟨C, c, ε, hC, hc, hε, hbound⟩ := h k hk
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 2, paper_decay hc hε] with n hn hd
  exact (hbound n hn).trans (by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hd (by positivity))

theorem of_original_lean (h : QuantitativeDensityTheorem) :
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2_H2_R1.H2 := by
  apply registered_of_interval_log_square
  intro k hk
  obtain ⟨C, c, η, hC, hc, hη, hbound⟩ := h k hk
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 3, lean_decay hc hη] with n hn hd
  exact (hbound n hn).trans (by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hd (by positivity))

#print axioms of_paper
#print axioms of_original_lean

end Erdos142Transport
