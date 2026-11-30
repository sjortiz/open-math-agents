# Cubic edge-color certificate verifier

This draft checks a verifier for the complement of the Boolean language of encoded simple cubic graphs that lack a proper three-edge coloring. The encoding consists of a unary vertex count, a zero delimiter and a row-major adjacency matrix. A color certificate uses two bit planes. For malformed graph words, the complement verifier accepts the empty certificate.

Run the full check against a built checkout of [Formal Conjectures at commit 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), with Lean 4.33.1 and Lake available. For a checkout with unbuilt dependencies, run the following in that checkout first.

```sh
lake exe cache get
lake build FormalConjectures.Wikipedia.BergeFulkersonConjecture FormalConjecturesForMathlib.Computability.Complexity
```

Then run this from the package directory.

```sh
./check.sh /absolute/path/to/formal-conjectures
```

The script checks the upstream commit, starts with an empty output directory, checks each package source with warnings treated as errors and removes the build products on exit. The final machine-time and generator modules are required. Their six audited theorem reports must each list exactly propext, Classical.choice, and Quot.sound. The fast array-based scan has a separate correctness theorem and an explicitly scoped payload-probe budget.

CubicHardFamilies.lean proves that absence of a length-optimal proof system for this graph language is equivalent to the existence, against each candidate system, of a polynomial-time generator of arbitrarily long positive instances whose shortest proofs exceed any proposed polynomial bound in seed length. Establishing the existence of such generators, and hence the lower bound, remains open.

## Sources

- The generic FinTM2 combinators come from the [pinned public square-root-sum proof](https://github.com/lefttosolve2/open-math-agents/blob/e708192ed7a670a5a362942a33eaa3a03a850bab/proofs/PolyTime.isPolyTime_squareRootSumTwoSided.R1.H4.lean). The SHA-256 of the public source is `6ff710bfefe55ea6ddffb34bbc4e71457c6ee8c2e50ca18d53e0e247ab702fa5`. The bundled generic prefix runs from original lines 10–4108. Its header documents the import replacements and ten exported encoding lemmas. It is byte-for-byte the local PNPResearch/PolyTimePrimitives.lean adaptation, SHA-256 `1e812257637cf364d24899a064ad95d5e0b167bab50645581ea30a3887390e6e`. The public project's Apache license and NOTICE are included.
- VerifierEncodingFacts.lean contains three short supporting lemmas on Boolean-list length, natural-number encoding length, and polynomial-time equality of natural numbers. Their proofs are copied from the local PNPResearch RawNatDecoder, SubsetSumCertificates and TypedSubsetSumVerifier modules. Their namespaces match those expected by the verifier sources.
- CubicProofLanguage.lean retains the definitions and proofs through `accepts_encode_iff` from the local cubic graph language. Its direct imports replace dependencies on downstream G52 and proof-system results. The certificate and scan use the same language, layout and complement predicate as the canonical sources. CubicVerifierMachine.lean imports VerifierEncodingFacts in place of two broader dependencies.
