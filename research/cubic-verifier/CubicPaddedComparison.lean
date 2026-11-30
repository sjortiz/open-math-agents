import CubicExhaustiveSystem
import CubicEasyFamily
import Mathlib.Analysis.SpecificLimits.Normed

/-! Comparing the lengths of proofs produced by the padded graph system
with a system that accepts a polynomial-time recognizable family directly. -/
namespace CubicPaddedComparison

open ComplexityTheory ProofSystemTransfer CubicExhaustiveSystem Filter Asymptotics

private theorem eventual_domination (p : Polynomial ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, p.eval n < 2^n := by
  have small : (fun n : ℕ => (↑(p.eval n) : ℝ)) =o[atTop] (fun n : ℕ => (2 : ℝ)^n) := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simpa only [Polynomial.eval_add, Nat.cast_add] using ha.add hb
    | monomial k c =>
      have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k (r := 2) (by norm_num)).const_mul_left (c : ℝ)
      simpa only [Polynomial.eval_monomial, Nat.cast_mul, Nat.cast_pow] using h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (small.def (show 0 < (1 : ℝ)/2 by norm_num))
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have pos : (0 : ℝ) < 2^n := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (↑(p.eval n) : ℝ) by positivity), abs_of_pos pos] at h
  have strict : (↑(p.eval n) : ℝ) < 2^n := by linarith
  exact_mod_cast strict

/-- A surjective competitor can recognize an easy infinite family with a one-bit
tag. Its outputs on that family have short proofs, even when its other branch
uses exhaustive padding. -/
theorem competitor_of_easy_family (easy : W → Bool) (ht : IsPolyTime easy)
    (hs : ∀ w, easy w = true → CubicProofLanguage.language w = true)
    (unbounded : ∀ N, ∃ w : W, N ≤ w.length ∧ easy w = true) :
    ∃ F : W → W, System CubicProofLanguage.language F ∧
      (∀ x, easy x = true → F (true :: x) = x) ∧ ¬ Simulates cubicSystem F := by
  let unpack := PNPResearch.TypedSubsetSumVerifier.maskUncons
  have hu : IsPolyTime unpack := PNPResearch.TypedSubsetSumVerifier.isPolyTime_maskUncons
  have tailTime := PolyTimeSqrtH4Proof.isPolyTime_comp hu PolyTimeSqrtH4Proof.isPolyTime_snd
  let F (w : W) := let u := unpack w
                     if u.1 then (if easy u.2 then u.2 else cubicSystem u.2) else cubicSystem u.2
  have hF : IsPolyTime F := by
    have hSlow := PolyTimeSqrtH4Proof.isPolyTime_comp tailTime cubicSystem_spec.1
    have hFast := PolyTimeSqrtH4Proof.isPolyTime_ite
      (PolyTimeSqrtH4Proof.isPolyTime_comp tailTime ht) tailTime hSlow
    exact PolyTimeSqrtH4Proof.isPolyTime_ite
      (PolyTimeSqrtH4Proof.isPolyTime_comp hu PolyTimeSqrtH4Proof.isPolyTime_fst) hFast hSlow
  have slowSound (v : W) := (cubicSystem_spec.2 (cubicSystem v)).mpr ⟨v, rfl⟩
  have fast (x : W) (success : easy x = true) : F (true :: x) = x := by
    simp [F, unpack, PNPResearch.TypedSubsetSumVerifier.maskUncons, success]
  refine ⟨F, ⟨hF, fun x => ⟨?_, ?_⟩⟩, fast, ?_⟩
  · intro hx
    obtain ⟨v, rfl⟩ := (cubicSystem_spec.2 x).mp hx
    exact ⟨false :: v,rfl⟩
  · rintro ⟨v, rfl⟩
    dsimp only [F]
    split
    · split
      · exact hs _ ‹_›
      · apply slowSound
    · apply slowSound
  · apply no_simulation_of_short_seeds
    intro p
    have ⟨N, hN⟩ := eventual_domination (p.comp (Polynomial.X + 1))
    obtain ⟨x, hx, success⟩ := unbounded (max N (anchor.length+1))
    have hn : N ≤ x.length := le_trans (le_max_left _ _) hx
    have hd : anchor.length < x.length := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hx)
    have hne : x ≠ anchor := fun e => (Nat.ne_of_gt hd) (congrArg List.length e)
    have same := fast x success
    refine ⟨true :: x, by rwa [same], ?_⟩
    rw [same, List.length_cons]
    have ht := hN _ hn
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at ht
    exact lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega))

/-- The explicit padded system fails to simulate a concrete competitor. The
competitor has one-bit-tagged proofs for the bridge graph with any number
of disjoint copies of the complete graph on four vertices. -/
theorem cubicSystem_not_length_optimal :
    ∃ F : W → W, System CubicProofLanguage.language F ∧
      (∀ k, F (true :: CubicEasyFamily.familyWord k) = CubicEasyFamily.familyWord k) ∧
      ¬ Simulates cubicSystem F := by
  have unbounded (N : ℕ) := CubicEasyFamily.unbounded N
  obtain ⟨F, hF, fast, fails⟩ := competitor_of_easy_family CubicEasyFamily.recognize
    CubicEasyFamily.recognize_time CubicEasyFamily.recognize_sound (fun N => by
      obtain ⟨w, length_gt, recognized, _⟩ := unbounded N
      exact ⟨w, length_gt.le, recognized⟩)
  exact ⟨F, hF, fun k => fast _ (CubicEasyFamily.family_recognized k), fails⟩

#print axioms competitor_of_easy_family
#print axioms cubicSystem_not_length_optimal

end CubicPaddedComparison
