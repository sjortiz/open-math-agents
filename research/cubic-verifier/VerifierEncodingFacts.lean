import PNPResearch.PolyTimePrimitives
import Mathlib.Data.Nat.Size

/-! Standalone extracts of three encoding lemmas from the PNPResearch evidence
modules. The original namespaces preserve the verifier proof statements. -/
open ComplexityTheory PolyTimeSqrtH4Proof BitstringEncoding
namespace PNPResearch.RawDelimiterParser
lemma boolList_encode_length (bits : List Bool) :
    (bitEncode bits).length = 3 * bits.length := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    simp only [bitEncode_cons, List.length_append, length_delimit, bitEncode_bool,
      ih, List.length_cons, List.length_nil]
    omega

end PNPResearch.RawDelimiterParser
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
