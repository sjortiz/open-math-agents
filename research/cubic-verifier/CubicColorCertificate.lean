import CubicProofLanguage
import Mathlib.Data.List.OfFn

/-! A bitstring verifier and bounded certificates for proper cubic edge coloring. -/

namespace CubicColorCertificate

open SimpleGraph

/-- Recover the unary vertex count from the first zero. -/
def order : List Bool → ℕ
  | true :: rest => order rest + 1
  | _ => 0

private theorem order_header (n : ℕ) (bits : List Bool) :
    order (List.replicate n true ++ false :: bits) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, order, ih]

private def index {n : ℕ} (u v : Fin n) : Fin (n * n) := finProdFinEquiv (u, v)

/-- Decode a color from two Boolean planes. Every pair of bits denotes a color. -/
def colorAt {n : ℕ} (certificate : List Bool) (u v : Fin n) : Fin 3 :=
  let k := (index u v).val
  if certificate[k]?.getD false then 0
  else if certificate[n * n + k]?.getD false then 1
  else 2

private theorem bit_ofFn {m : ℕ} (f : Fin m → Bool) (i : Fin m) :
    (List.ofFn f)[i.val]?.getD false = f i := by
  simp [i.isLt]

private def verifyAt (n : ℕ) (word certificate : List Bool) : Bool :=
  let adjacency := word.drop (n + 1)
  let adj (u v : Fin n) := adjacency[(index u v).val]?.getD false = true
  let color (u v : Fin n) := colorAt certificate u v
  decide (certificate.length = 2 * n * n ∧
    (∀ u v, adj u v → color u v = color v u) ∧
    ∀ u v w, adj u v → adj u w → v ≠ w → color u v ≠ color u w)

/-- Verifies the coloring against the input matrix. Correctness is stated
on encodings of valid graphs. -/
def verify (word certificate : List Bool) : Bool := verifyAt (order word) word certificate

theorem verify_encode_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (certificate : List Bool) :
    verify (CubicProofLanguage.encode G) certificate = true ↔
      certificate.length = 2 * n * n ∧
      (∀ u v, G.Adj u v → colorAt certificate u v = colorAt certificate v u) ∧
      ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w →
        colorAt certificate u v ≠ colorAt certificate u w := by
  have ho : order (CubicProofLanguage.encode G) = n := order_header n _
  rw [verify, ho]
  have hadj (u v : Fin n) :
      ((CubicProofLanguage.encode G).drop (n + 1))[(index u v).val]?.getD false = true ↔
        G.Adj u v := by
    simp only [CubicProofLanguage.encode, List.drop_append, List.length_replicate,
      show n + 1 - n = 1 by omega, List.drop_replicate, show n - (n + 1) = 0 by omega,
      List.replicate_zero, List.nil_append, List.drop_succ_cons, List.drop_zero, bit_ofFn, index,
      Equiv.symm_apply_apply, decide_eq_true_eq]
  simp only [verifyAt, decide_eq_true_eq, hadj]

/-- The two-plane encoding chooses one bit for color zero and another for one. -/
def encodeColors {n : ℕ} (color : Fin n → Fin n → Fin 3) : List Bool :=
  let plane (c : Fin 3) := List.ofFn (fun i : Fin (n * n) =>
    let uv := finProdFinEquiv.symm i
    decide (color uv.1 uv.2 = c))
  plane 0 ++ plane 1

theorem encodeColors_length {n : ℕ} (color : Fin n → Fin n → Fin 3) :
    (encodeColors color).length = 2 * n * n := by
  simp [encodeColors]
  ring

theorem colorAt_encodeColors {n : ℕ} (color : Fin n → Fin n → Fin 3) (u v : Fin n) :
    colorAt (encodeColors color) u v = color u v := by
  let k := (index u v).val
  have hk : k < n * n := (index u v).isLt
  have hge : ¬ n * n + k < n * n := by omega
  have hdiff : n * n + k - n * n = k := by omega
  change (if (encodeColors color)[k]?.getD false then 0
    else if (encodeColors color)[n * n + k]?.getD false then 1 else 2) = color u v
  simp only [encodeColors, List.getElem?_append, List.length_ofFn, if_pos hk, if_neg hge,
    hdiff]
  simp only [k, bit_ofFn, index, Equiv.symm_apply_apply, decide_eq_true_eq]
  generalize color u v = c
  fin_cases c <;> decide

theorem exists_verified_certificate_iff {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (∃ certificate, verify (CubicProofLanguage.encode G) certificate = true) ↔
      G.lineGraph.Colorable 3 := by
  constructor
  · rintro ⟨certificate, hverify⟩
    obtain ⟨_, hsym, hproper⟩ := (verify_encode_iff G certificate).mp hverify
    let paint (u v : Fin n) : Fin 3 :=
      if G.Adj u v then colorAt certificate u v else 0
    have paint_sym (u v : Fin n) : paint u v = paint v u := by
      by_cases h : G.Adj u v
      · simpa [paint, h, h.symm] using hsym u v h
      · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
        simp [paint, h, h']
    let color : Sym2 (Fin n) → Fin 3 := Sym2.lift ⟨paint, paint_sym⟩
    refine ⟨⟨fun e => color e.val, ?_⟩⟩
    intro e f h
    obtain ⟨hne, u, heu, hfu⟩ := lineGraph_adj_iff_exists.mp h
    obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp heu
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hfu
    have huv : G.Adj u v := by simpa [hv] using e.property
    have huw : G.Adj u w := by simpa [hw] using f.property
    have hvw : v ≠ w := by
      intro eq
      exact hne (Subtype.ext (by rw [hv, hw, eq]))
    simpa [hv, hw, color, paint, huv, huw] using hproper u v w huv huw hvw
  · rintro ⟨color⟩
    let paint (u v : Fin n) : Fin 3 :=
      if h : G.Adj u v then color ⟨s(u,v), h⟩ else 0
    refine ⟨encodeColors paint, (verify_encode_iff _ _).mpr
      ⟨encodeColors_length paint, ?_, ?_⟩⟩
    · intro u v h
      rw [colorAt_encodeColors, colorAt_encodeColors]
      simp only [paint, dif_pos h, dif_pos h.symm]
      exact congrArg color (Subtype.ext Sym2.eq_swap)
    · intro u v w hv hw hne
      rw [colorAt_encodeColors, colorAt_encodeColors]
      simp only [paint, dif_pos hv, dif_pos hw]
      apply color.valid
      rw [lineGraph_adj_iff_exists]
      refine ⟨fun eq => hne ?_, u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      have same := congrArg Subtype.val eq
      simp only [Sym2.eq_iff] at same
      rcases same with ⟨-, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl

theorem verified_certificate_length_le {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (certificate : List Bool)
    (h : verify (CubicProofLanguage.encode G) certificate = true) :
    certificate.length ≤ 2 * (CubicProofLanguage.encode G).length := by
  rw [((verify_encode_iff G certificate).mp h).1, CubicProofLanguage.encode_length, Nat.mul_assoc]
  omega

theorem verified_certificate_iff_not_accepted {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (h : BergeFulkersonConjecture.IsCubic G) :
    (∃ certificate, verify (CubicProofLanguage.encode G) certificate = true) ↔
      ¬ CubicProofLanguage.Accepts (CubicProofLanguage.encode G) := by
  classical
  rw [exists_verified_certificate_iff, CubicProofLanguage.accepts_encode_iff]
  simp [h]

private def header (n : ℕ) : List Bool := List.replicate n true ++ [false]

private theorem header_length (n : ℕ) : (header n).length = n + 1 := by
  simp [header]

private def matrix (n : ℕ) (word : List Bool) : List Bool := word.drop (n + 1)

private def adjBit {n : ℕ} (bits : List Bool) (u v : Fin n) : Bool :=
  bits[(index u v).val]?.getD false

private theorem encode_split {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    CubicProofLanguage.encode G = header n ++ List.ofFn (fun k : Fin (n*n) =>
      let uv := finProdFinEquiv.symm k
      decide (G.Adj uv.1 uv.2)) := by
  simp [CubicProofLanguage.encode, header]

private def validAt (n : ℕ) (word : List Bool) : Bool :=
  let bits := matrix n word
  decide (word.take (n + 1) = header n ∧ bits.length = n * n ∧
    (∀ v : Fin n, adjBit bits v v = false) ∧
    (∀ u v : Fin n, adjBit bits u v = adjBit bits v u) ∧
    ∀ v : Fin n, (Finset.univ.filter fun u => adjBit bits v u = true).card = 3)

/-- Check the exact encoding format and the simple cubic graph conditions. -/
def valid (word : List Bool) : Bool := validAt (order word) word

private theorem exists_valid_encoding_of_valid (word : List Bool) (h : valid word = true) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (adjDec : DecidableRel G.Adj),
      letI := adjDec
      CubicProofLanguage.encode G = word ∧ BergeFulkersonConjecture.IsCubic G := by
  let n := order word
  let bits := matrix n word
  simp only [valid, validAt, decide_eq_true_eq] at h
  obtain ⟨hheader, hlen, hloop, hsym, hdegree⟩ := h
  let G : SimpleGraph (Fin n) := {
    Adj := fun u v => adjBit bits u v = true
    symm := ⟨fun u v h => (hsym u v).symm.trans h⟩
    loopless := ⟨fun v h => Bool.false_ne_true ((hloop v).symm.trans h)⟩
  }
  have encodeAdj (k : Fin (n * n)) :
      (let uv := finProdFinEquiv.symm k; decide (G.Adj uv.1 uv.2)) =
        bits[k.val]?.getD false := by
    let uv := finProdFinEquiv.symm k
    have hIdx : index uv.1 uv.2 = k := Equiv.apply_symm_apply _ _
    change decide (bits[(index uv.1 uv.2).val]?.getD false = true) = _
    rw [hIdx]
    cases bits[k.val]?.getD false <;> rfl
  refine ⟨n, G, fun _ _ => inferInstanceAs (Decidable (_ = true)), ?_, ?_⟩
  · rw [encode_split]
    have hbits : List.ofFn (fun k : Fin (n*n) => bits[k.val]?.getD false) = bits := by
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using hlen.symm
      · intro k hk hk'
        simp [hk']
    simp_rw [encodeAdj]
    rw [hbits, ← hheader]
    exact List.take_append_drop _ _
  · intro v
    rw [← card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    exact hdegree v

theorem valid_encode_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    valid (CubicProofLanguage.encode G) = true ↔ BergeFulkersonConjecture.IsCubic G := by
  have ho : order (CubicProofLanguage.encode G) = n := order_header n _
  rw [valid, ho, encode_split]
  simp only [validAt, decide_eq_true_eq]
  have hmatrix (bits : List Bool) : matrix n (header n ++ bits) = bits := by
    unfold matrix
    rw [← header_length n, List.drop_left]
  simp only [← header_length n, List.take_left, true_and]
  rw [hmatrix]
  have entry (u v : Fin n) :
      adjBit (List.ofFn (fun k : Fin (n*n) => let uv := finProdFinEquiv.symm k
          decide (G.Adj uv.1 uv.2))) u v = decide (G.Adj u v) := by
    simp only [adjBit, index, bit_ofFn, Equiv.symm_apply_apply]
  simp only [entry, List.length_ofFn, true_and]
  constructor
  · rintro ⟨_, _, degree⟩ v
    rw [← card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    simpa using degree v
  · intro degree
    refine ⟨fun v => by simp, fun u v => by simp [G.adj_comm u v], fun v => ?_⟩
    have h := degree v
    rw [← card_neighborFinset_eq_degree, G.neighborFinset_eq_filter] at h
    simpa using h

/-- Verifies membership in the complement, using the empty certificate for
inputs that do not encode a simple cubic graph. -/
def verifyComplement (word certificate : List Bool) : Bool :=
  if valid word then verify word certificate else certificate.isEmpty

theorem verified_complement_iff (word : List Bool) :
    (∃ certificate, verifyComplement word certificate = true) ↔
      CubicProofLanguage.language word = false := by
  classical
  cases hv : valid word with
  | false =>
      have notAccepted : ¬ CubicProofLanguage.Accepts word := by
        rintro ⟨n, G, inst, encode_eq, cubic, _⟩
        have encoded := @valid_encode_iff n G inst
        rw [encode_eq, hv] at encoded
        cases encoded.mpr cubic
      have hr : CubicProofLanguage.language word = false := by
        cases h : CubicProofLanguage.language word
        · rfl
        · exact (notAccepted ((CubicProofLanguage.language_spec word).mp h)).elim
      simp [verifyComplement, hv, hr]
  | true =>
      obtain ⟨n, G, inst, rfl, cubic⟩ := exists_valid_encoding_of_valid word hv
      let adj : DecidableRel G.Adj := inst
      have h := @verified_certificate_iff_not_accepted n G adj cubic
      simp only [verifyComplement, hv, if_true]
      rw [h, ← CubicProofLanguage.language_spec]
      simp

theorem verified_complement_length_le (word certificate : List Bool)
    (h : verifyComplement word certificate = true) :
    certificate.length ≤ 2 * word.length := by
  cases hv : valid word with
  | false =>
      simp [verifyComplement, hv] at h
      simp [h]
  | true =>
      obtain ⟨n, G, inst, rfl, _⟩ := exists_valid_encoding_of_valid word hv
      exact @verified_certificate_length_le n G inst certificate (by simpa [verifyComplement, hv] using h)

/-- The remaining obligation for catalogue coNP membership is the machine
runtime proof for the concrete verifier. -/
theorem coNP_of_verifier_polytime
    (hTime : ComplexityTheory.IsPolyTime
      (fun input : List Bool × List Bool => verifyComplement input.1 input.2)) :
    CubicProofLanguage.language ∈ ComplexityTheory.coNP := by
  change CubicProofLanguage.languageᶜ ∈ ComplexityTheory.NP
  refine ⟨Polynomial.C 2 * Polynomial.X, _, hTime, ?_⟩
  intro word
  change (!CubicProofLanguage.language word) = true ↔
    ∃ witness : List Bool, witness.length ≤ (Polynomial.C 2 * Polynomial.X).eval word.length ∧
      verifyComplement word witness = true
  simp only [Bool.not_eq_true', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [← verified_complement_iff]
  exact ⟨fun ⟨w, hw⟩ => ⟨w, verified_complement_length_le word w hw, hw⟩,
    fun ⟨w, _, hw⟩ => ⟨w, hw⟩⟩

#print axioms coNP_of_verifier_polytime
#print axioms valid_encode_iff
#print axioms verified_complement_iff
#print axioms verified_complement_length_le
#print axioms verify_encode_iff
#print axioms exists_verified_certificate_iff
#print axioms verified_certificate_length_le
#print axioms verified_certificate_iff_not_accepted

end CubicColorCertificate
