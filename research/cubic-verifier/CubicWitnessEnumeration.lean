import CubicHardFamilies

/-! A polynomial-time natural-index decoder covering all bounded bitstrings. -/

namespace CubicWitnessEnumeration

open Computability ComplexityTheory
open PolyTimeSqrtH4Proof PNPResearch.TypedSubsetSumVerifier

/-- Read a natural in big-endian order and remove its leading sentinel bit. -/
def decode (n : ℕ) : List Bool := (maskUncons (encodeNat n).reverse).2

theorem decode_time : IsPolyTime decode := by
  unfold decode
  exact isPolyTime_comp (isPolyTime_comp isPolyTime_bitsMSB isPolyTime_maskUncons)
    (isPolyTime_snd (α := Bool) (β := List Bool))

private def pack : List Bool → PosNum
  | [] => PosNum.one
  | false :: bs => (pack bs).bit0
  | true :: bs => (pack bs).bit1

private theorem encode_pack (bs : List Bool) : encodePosNum (pack bs) = bs ++ [true] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      cases b <;> simp [pack, encodePosNum, ih]

private theorem pack_lt (bs : List Bool) : (pack bs : ℕ) < 2 ^ (bs.length + 1) := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
      simp only [List.length_cons, Nat.pow_succ _ (bs.length + 1)]
      cases b <;> simp only [pack, PosNum.cast_bit0, PosNum.cast_bit1] <;> omega

/-- The index for a word is its big-endian binary representation prefixed by one. -/
def code (word : List Bool) : ℕ := (Num.pos (pack word.reverse) : ℕ)

private theorem encode_code (word : List Bool) :
    encodeNat (code word) = word.reverse ++ [true] := by
  unfold code encodeNat
  rw [Num.of_to_nat]
  exact encode_pack word.reverse

theorem decode_code (word : List Bool) : decode (code word) = word := by
  simp [decode, encode_code, maskUncons]

theorem code_lt (word : List Bool) : code word < 2 ^ (word.length + 1) := by
  simpa only [code, Num.cast_pos, List.length_reverse] using pack_lt word.reverse

/-- A padded search through this bound must encounter the supplied word. -/
theorem exists_index (word : List Bool) :
    ∃ i < 2 ^ (word.length + 1), decode i = word :=
  ⟨code word, code_lt word, decode_code word⟩

#print axioms decode_time
#print axioms decode_code
#print axioms code_lt
#print axioms exists_index

end CubicWitnessEnumeration
