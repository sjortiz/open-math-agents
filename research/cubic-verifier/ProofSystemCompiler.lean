import PublishedCoNPProofSystems
import CoNPRoutes
import PNPResearch.RawDelimiterParser
import VerifierEncodingFacts

/-! # A polynomial-time verifier wrapper for a proposed LeftToSolve reduction

The H1 and H2 names are from @davegoldblatt's PR #113373, pinned at
02fd20a24b5eafb1490f22022a157f03af0621dd. The imported proposal and the
polynomial-time raw delimiter parser are identified in lefttosolve_edges.json.
This proof composes the existing total parser with the witness-length check.

https://lefttosolve.com/p/ComplexityTheory.NP_ne_coNP
https://github.com/lefttosolve2/open-math-agents/pull/113373
-/

namespace ProofSystemCompiler

open ComplexityTheory PolyTimeSqrtH4Proof BitstringEncoding
open PNPResearch.RawDelimiterParser

abbrev Parsed := Bool × (List Bool × List Bool)

theorem compiler : OMA.R_ComplexityTheory_NP_ne_coNP_R1.H1 := by
  intro p R a hR
  have hdata : IsPolyTime (fun t : Parsed => t.2) := isPolyTime_snd
  have hx : IsPolyTime (fun t : Parsed => t.2.1) := isPolyTime_comp hdata isPolyTime_fst
  have hw : IsPolyTime (fun t : Parsed => t.2.2) := isPolyTime_comp hdata isPolyTime_snd
  have hb : IsPolyTime (fun t : Parsed => decide (t.2.2.length ≤ p.eval t.2.1.length)) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_comp hw isPolyTime_listLength)
      (isPolyTime_comp (isPolyTime_comp hx isPolyTime_listLength) (evalPoly p))) isPolyTime_leNat
  let body (t : Parsed) : List Bool :=
    if t.1 then (if decide (t.2.2.length ≤ p.eval t.2.1.length) then
      (if R t.2 then t.2.1 else a) else a) else a
  have hbody : IsPolyTime body := isPolyTime_ite isPolyTime_fst
    (isPolyTime_ite hb (isPolyTime_ite (isPolyTime_comp hdata hR) hx (isPolyTime_const a))
      (isPolyTime_const a)) (isPolyTime_const a)
  have h := isPolyTime_comp isPolyTime_undelimit hbody
  convert h using 1
  funext z
  cases hp : undelimit z with
  | none => simp [body]
  | some pair =>
    rcases pair with ⟨x, w⟩
    by_cases hbnd : w.length ≤ p.eval x.length <;> simp [body, hbnd]

/-- H2 alone now implies both separations along this particular proposal. -/
theorem separations_of_H2 (h : OMA.R_ComplexityTheory_NP_ne_coNP_R1.H2) :
    NP ≠ coNP ∧ P ≠ NP := by
  have hsep := OMA.R_ComplexityTheory_NP_ne_coNP_R1.main compiler h
  exact ⟨hsep, CoNPRoutes.p_ne_NP_of_NP_ne_coNP hsep⟩

#print axioms compiler
#print axioms separations_of_H2

end ProofSystemCompiler
