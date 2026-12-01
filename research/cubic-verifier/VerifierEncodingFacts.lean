import PNPResearch.PolyTimePrimitives
import PNPResearch.RawDelimiterSemantics
import Mathlib.Data.Nat.Size

/-! Standalone extracts of encoding and evaluation lemmas from the PNPResearch evidence
modules. The original namespaces preserve the verifier proof statements. -/
open ComplexityTheory PolyTimeSqrtH4Proof BitstringEncoding
namespace PNPResearch.SubsetSumCertificates
theorem nat_bitEncode_length (n : ℕ) : (bitEncode n).length = n.size := by
  have hpos : ∀ p : PosNum, (Computability.encodePosNum p).length = p.natSize := by
    intro p
    induction p <;> simp_all [Computability.encodePosNum, PosNum.natSize]
  have hnum : ∀ m : Num, (Computability.encodeNum m).length = m.natSize := by
    intro m
    cases m with
    | zero => rfl
    | pos p => exact hpos p
  calc
    (bitEncode n).length = (n : Num).natSize := hnum (n : Num)
    _ = n.size := by rw [Num.natSize_to_nat, Num.to_of_nat]

end PNPResearch.SubsetSumCertificates
namespace PNPResearch.TypedSubsetSumVerifier
theorem isPolyTime_natEq : IsPolyTime (fun p : ℕ × ℕ => p.1 == p.2) := by
  have hge := isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst)
    isPolyTime_leNat
  have h := isPolyTime_ite isPolyTime_leNat hge (isPolyTime_const false)
  have heq : (fun p : ℕ × ℕ => p.1 == p.2) =
      (fun p => if decide (p.1 ≤ p.2) then decide (p.2 ≤ p.1) else false) := by
    funext ⟨a, b⟩
    rw [Bool.beq_eq_decide_eq]
    by_cases hab : a = b
    · subst b; simp
    · by_cases hle : a ≤ b
      · have hge : ¬ b ≤ a := by omega
        simp [hab, hle, hge]
      · simp [hab, hle]
  rw [heq]
  exact h

end PNPResearch.TypedSubsetSumVerifier

-- Polynomial evaluation proof from ProofSystemCompiler.lean in the canonical research workspace.
namespace ProofSystemCompiler
theorem evalPoly (p : Polynomial ℕ) : IsPolyTime (fun x : ℕ => p.eval x) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using (isPolyTime_const (α := ℕ) a)
  | add p q hp hq =>
    simpa using (isPolyTime_comp (isPolyTime_pair hp hq) isPolyTime_addNat)
  | monomial n a ih =>
    simpa [pow_succ, mul_assoc] using
      (isPolyTime_comp (isPolyTime_pair ih (isPolyTime_id (α := ℕ))) isPolyTime_mulNat)

end ProofSystemCompiler
