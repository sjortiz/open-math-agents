import FormalConjecturesForMathlib.Computability.Complexity

/-! Complementation relates the P versus NP and NP versus coNP questions. -/

namespace CoNPRoutes

open ComplexityTheory

/-- The Boolean output encoding is a singleton. Swapping its two alphabet symbols
therefore complements the language with exactly the same machine and time bound. -/
theorem compl_mem_P {L : DecisionProblem} (h : L ∈ P) : Lᶜ ∈ P := by
  obtain ⟨M⟩ := h
  let flip : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  refine ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet,
            outputAlphabet := M.outputAlphabet.trans flip, time := M.time,
            outputsFun := ?_ }⟩
  intro x
  have he : flip.invFun (Lᶜ x) = L x := by
    change Bool.not (Bool.not (L x)) = L x
    exact Bool.not_not _
  change Turing.TM2OutputsInTime _ _ (some [M.outputAlphabet.invFun (flip.invFun (Lᶜ x))]) _
  rw [he]
  exact M.outputsFun x

/-- Taking the pointwise complement of each language in a class. -/
def coClass (C : DecisionComplexityClass) : DecisionComplexityClass := { L | Lᶜ ∈ C }

theorem coClass_coClass (C : DecisionComplexityClass) : coClass (coClass C) = C := by
  ext L
  change Lᶜᶜ ∈ C ↔ L ∈ C
  simp

theorem coClass_P : coClass P = P := by
  ext L
  constructor
  · intro h
    simpa using compl_mem_P (L := Lᶜ) h
  · exact compl_mem_P

theorem p_eq_coNP_iff_p_eq_NP : P = coNP ↔ P = NP := by
  constructor <;> intro h
  · calc
      P = coClass P := coClass_P.symm
      _ = coClass (coClass NP) := congrArg coClass h
      _ = NP := coClass_coClass NP
  · calc
      P = coClass P := coClass_P.symm
      _ = coClass NP := congrArg coClass h
      _ = coNP := rfl

theorem p_ne_NP_of_NP_ne_coNP (h : NP ≠ coNP) : P ≠ NP :=
  fun e => h (e.symm.trans (p_eq_coNP_iff_p_eq_NP.mpr e))

/-- A single NP language whose complement lacks an NP verifier suffices, and
every separation of NP and coNP gives such a language. -/
theorem NP_ne_coNP_iff_exists : NP ≠ coNP ↔ ∃ L ∈ NP, Lᶜ ∉ NP := by
  classical
  constructor
  · contrapose!
    intro closed
    ext L
    change L ∈ NP ↔ Lᶜ ∈ NP
    exact ⟨closed L, fun h => by simpa using closed Lᶜ h⟩
  · rintro ⟨L, hL, hc⟩ e
    exact hc (show L ∈ coNP from e ▸ hL)

#print axioms compl_mem_P
#print axioms coClass_coClass
#print axioms coClass_P
#print axioms p_eq_coNP_iff_p_eq_NP
#print axioms p_ne_NP_of_NP_ne_coNP
#print axioms NP_ne_coNP_iff_exists

end CoNPRoutes
