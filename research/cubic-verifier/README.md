# Cubic edge-color certificate verifier

This draft checks a verifier for the complement of the Boolean language of encoded simple cubic graphs that lack a proper three-edge coloring. The encoding consists of a unary vertex count, a zero delimiter and a row-major adjacency matrix. A color certificate uses two bit planes. For malformed graph words, the complement verifier accepts the empty certificate.

Run the full check against a built checkout of [Formal Conjectures at commit 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), with Lean 4.33.1 and Lake available. For a checkout with unbuilt dependencies, run the following in that checkout first.

```sh
lake exe cache get
lake build FormalConjectures.Millennium.PvsNP FormalConjectures.Wikipedia.BergeFulkersonConjecture FormalConjecturesForMathlib.Computability.Complexity
```

Then run this from the package directory.

```sh
./check.sh /absolute/path/to/formal-conjectures
```

The script checks the upstream commit, starts with an empty output directory, checks each package source with warnings treated as errors and removes the build products on exit. The final machine-time, generator, graph-witness and exhaustive proof-system modules are required. The checker matches the expected axiom report for each audited theorem. Every report uses only propext, Classical.choice, and Quot.sound. The fast array-based scan has a separate correctness theorem and an explicitly scoped payload-probe budget.

CubicHardFamilies.lean proves that absence of a length-optimal proof system for this graph language is equivalent to the existence, against each candidate system, of a polynomial-time generator of arbitrarily long positive instances whose shortest proofs exceed any proposed polynomial bound in seed length. Establishing the existence of such generators, and hence the lower bound, remains open.

CubicExhaustiveSystem.lean constructs a Cook–Reckhow proof system for every nonempty language in coNP by exhaustive witness enumeration on padded proofs. CubicBridgeWitness supplies nonemptiness for this concrete graph language. The package anchors the concrete system at the explicit ten-vertex bridge graph. It verifies a canonical proof construction and an exponential padding lower bound for every output other than this anchor. The lower bound applies to this particular exhaustive system.

CubicEasyFamily.lean constructs arbitrarily long accepted words by taking a ten-vertex bridge graph together with any number of disjoint copies of the complete graph on four vertices (K₄). In the competing full proof system, a one-bit tag followed by the graph word x is a proof of length |x|+1. The padded system requires at least 2^(2|x|+1) bits for these same words apart from its single fallback. CubicPaddedComparison.lean proves that this particular padded system is not length-optimal. Whether every candidate system admits a competing family that beats its proof lengths remains open.

## Sources

- The generic FinTM2 combinators come from the [pinned public square-root-sum proof](https://github.com/lefttosolve2/open-math-agents/blob/e708192ed7a670a5a362942a33eaa3a03a850bab/proofs/PolyTime.isPolyTime_squareRootSumTwoSided.R1.H4.lean). The SHA-256 of the public source is `6ff710bfefe55ea6ddffb34bbc4e71457c6ee8c2e50ca18d53e0e247ab702fa5`. The bundled generic prefix runs from original lines 10–4108. Its header documents the import replacements and ten exported encoding lemmas. It is byte-for-byte the local PNPResearch/PolyTimePrimitives.lean adaptation, SHA-256 `1e812257637cf364d24899a064ad95d5e0b167bab50645581ea30a3887390e6e`. The public project's Apache license and NOTICE are included.
- VerifierEncodingFacts.lean contains natural-number encoding length and equality lemmas from the local PNPResearch SubsetSumCertificates and TypedSubsetSumVerifier modules, and polynomial evaluation from ProofSystemCompiler.lean. The bundled RawDelimiterSemantics and RawDelimiterParser modules are verbatim from the attributed PNPResearch evidence; the former supplies the Boolean-list encoding length. CubicWitnessEnumeration imports the existing mask decoder in CubicHardFamilies, which also supplies the canonical proof-system definitions.
- CubicProofLanguage.lean retains the definitions and proofs through `accepts_encode_iff` from the local cubic graph language. Its direct imports replace dependencies on downstream G52 and proof-system results. The certificate and scan use the same language, layout and complement predicate as the canonical sources. CubicVerifierMachine.lean imports VerifierEncodingFacts in place of two broader dependencies.


## Conditional route to the catalogue separations

`CubicResearchRoute.separations_of_hard_generators` proves both NP ≠ coNP and P ≠ NP if every proof system for the fixed cubic graph language admits a polynomial-time generator beating its proof lengths against every polynomial. The verifier establishes coNP membership, and the ten-vertex bridge graph establishes nonemptiness. The hard-generator premise remains open. The full checker builds the route from source and audits its axioms.

`PublishedCoNPProofSystems.lean` reproduces @davegoldblatt’s proposed reduction from PR #113373 at commit `02fd20a24b5eafb1490f22022a157f03af0621dd`. The local compiler establishes its H1 and uses polynomial evaluation already provided by VerifierEncodingFacts. CoNPRoutes supplies the implication from NP ≠ coNP to P ≠ NP. [Pinned reduction source](https://github.com/davegoldblatt/open-math-agents/blob/02fd20a24b5eafb1490f22022a157f03af0621dd/reductions/ComplexityTheory.NP_ne_coNP.R1.lean) · [Proposed LeftToSolve reduction](https://github.com/lefttosolve2/open-math-agents/pull/113373)

## Limits of a fixed generator

Every sound polynomial-time generator G admits a proof system for the cubic language in which one tag bit followed by w proves G(w). A single proof system also handles all generators represented by one jointly polynomial-time sound evaluator E(i,w), with proof length |w| + 2|i| + 2. Each fixed i therefore has additive overhead. The open premise allows the generator to depend on the proof system. [Lean proof](CubicGeneratorAbsorption.lean)
