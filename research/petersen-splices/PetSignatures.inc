
namespace PetersenBaseCertificate
open SimpleGraph BergeFulkersonConjecture

/-- The six actual perfect matchings in the checked table distinguish all
fifteen Petersen edges. -/
theorem separates : ∀ e∈petersenGraph.edgeSet, ∀ f∈petersenGraph.edgeSet,
    (∀ M : petersenGraph.Subgraph, M.IsPerfectMatching → (e ∈ M.edgeSet ↔ f ∈ M.edgeSet)) → e=f := by
  have perfect (i : Fin 6) : (matching i).IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    have h : ∀ j v, ∃ w, inTable j v w=true ∧ ∀ u, inTable j v u=true → u=w := by decide +kernel
    exact h i
  have distinguish : ∀ a b c d : PetersenVertex, petersenGraph.Adj a b → petersenGraph.Adj c d →
      (∀ i : Fin 6, inTable i a b=true ↔ inTable i c d=true) → s(a,b)=s(c,d) := by
    decide +kernel
  intro e he f hf hs
  induction e using Sym2.inductionOn with | _ a b =>
    induction f using Sym2.inductionOn with | _ c d =>
      exact distinguish a b c d he hf (fun i => hs (matching i) (perfect i))

end PetersenBaseCertificate
#print axioms PetersenBaseCertificate.separates
