# Counting satisfied constraints in the Unique Games reduction

The registered matrix-gap step asks for an encoded polynomial-time reduction from a promise on distinct-variable 3-XOR to a promise about permutation games. The source soundness threshold is 4/5 and the target soundness threshold is 99/100. [LeftToSolve statement](https://lefttosolve.com/p/wp-unique-games-conjecture.R1.H2.R1.H1.R1.H2.R1.H1)

MatrixCodec.lean proves that uniform sampling over a list of constraint positions gives its count of satisfied rows divided by its length. Repeated rows retain their multiplicity. For a nonempty finite assignment type, the corresponding real supremum is bounded above exactly when every assignment passes the rational count bound. The threshold on the maximum satisfied count is reached exactly when some labeling reaches it. The remaining two lemmas cover serialization of a permutation row given pointwise agreement, and allocating the rational error budget after the amplification parameter is known.

## Exact matrix-gap implication

`MatrixCatalogueAdapter.lean` and `MatrixSourceAdapter.lean` identify the catalogue's bit encodings, constraint counts, optimum values and target permutations with the representations used in OpenAI's proof. They preserve repeated constraints, the distinct-variable condition and the rational error budget. In OpenAI's Lean 4.34.1 environment, `MatrixWitness.lean` applies the published matrix parameters and their actual polynomial-time machine to prove the registered H1 unconditionally. The audit reports only `propext`, `Classical.choice` and `Quot.sound`. The mathematical construction is OpenAI's. [Exact witness](MatrixWitness.lean) · [Published parameter existence](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Decoding/MatrixGapFromInverseLemmas.lean) · [Published machine](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Machines/MachineSingleOrbitBridgeLemmas.lean)

On LeftToSolve's Lean 4.33.1 toolchain, the adapter establishes the registered H1 from existence of the encoded matrix certificates. It uses the original model and incidence modules plus source data definitions extracted verbatim from the pinned OpenAI files. The certificate constructor depends on the newer OpenAI proof library. An accepted proof under the catalogue checker still requires a compatible witness. [Catalogue adapter](MatrixCatalogueAdapter.lean) · [Source adapter](MatrixSourceAdapter.lean) · [Registered H1](https://lefttosolve.com/p/wp-unique-games-conjecture.R1.H2.R1.H1.R1.H2.R1.H1)

## Replay

Use a checkout of `openai/math` containing commit `3344da59991ed94f9ba711217b29c1d760badfa6`. From this package directory, run the catalogue check with a built Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

```sh
python3 check_matrix.py catalogue /path/to/openai/math /path/to/formal-conjectures
```

For the unconditional proof, check out the OpenAI commit and build the two source modules in its `lean` directory. Use that project as the final argument. The checker verifies the Lean and Mathlib pins and the Git blobs of the imported OpenAI sources before compiling the adapters and auditing the exact theorem.

```sh
(cd /path/to/openai/math/lean && lake exe cache get && lake build +OAI.Computability.UniqueGames.Decoding.MatrixGapFromInverseLemmas +OAI.Computability.UniqueGames.Machines.MachineSingleOrbitBridgeLemmas)
python3 check_matrix.py upstream /path/to/openai/math /path/to/openai/math/lean
```
