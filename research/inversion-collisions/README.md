# Necessary conditions for a witness to P versus NP R4.H1

[Registered step](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP.R4.H1) ·
[Immutable catalogue parent](https://github.com/lefttosolve2/open-math-agents/blob/d093b063996b4fb0ddbee6741baae5cffe0a8451/reductions/ComplexityTheory.P_ne_NP.R4.lean) ·
[Merged sibling](https://github.com/lefttosolve2/open-math-agents/pull/156596)

Run `./check.sh /path/to/built/formal-conjectures`. The script checks the
Formal Conjectures Git revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
and the included parent blob `e224d986923f151d6c19819810fe5b609425941e`,
then runs Lean 4.33.1 in an isolated temporary directory with warnings
treated as errors. The script prints the replay and axiom audits.

- `GuessMachine.lean` implements the uniform random-guess inverter as a
  three-stack finite TM2. Its input is the actual unary length, image,
  and coin tape separated by two delimiters. For every encoded argument,
  it drops the first two fields and outputs the third, with a polynomial
  time bound of `2 * X + 2` in the encoded length. This adapts the input
  scanner and run-composition machinery from @sjortiz's merged R4.H2
  proof, Git blob `c25dba4c10a84bdebc331d465964c4d9d54e53bc`. The
  sibling scanner emits the first two fields and discards the coins.
- `Collision.lean` counts the successful pairs in this exact experiment
  as the sum of the squares of the fibre sizes. It proves collision
  probability equals the sum of squared fibre masses and is at least the
  reciprocal of the image size. Every H1 witness has negligible collision
  probability and negligible mass on every individual fibre, and its
  image size eventually exceeds each power of the input length. The
  proof preserves the original computability and security clauses.
- `LengthBounds.lean` proves the finite bound
  `(mass of S)² ≤ |S| × collision`, and hence negligible mass on any
  polynomial-sized selection of outputs, uniformly over that selection.
  It bounds the mass of fibres of size at least a normalized threshold
  by collision divided by that threshold when the threshold is positive.
  It also proves that for each fixed `d` and each `k`, eventually the
  probability of an output of length at most `d * Nat.log2 n` is below
  `1/n^k`. This probability uses an exact event count on uniform words
  of length `n`.

The random-guess algorithm, its collision identity, and the negligible
collision consequence are classical. See Oded Goldreich,
*Foundations of Cryptography*, vol. 1, §2.2.1, p. 34, “Random-Guess
Algorithm A₁”. [Author's book page](https://www.wisdom.weizmann.ac.il/~oded/foc-vol1.html)

The verified statements constrain possible witnesses. Existence of a
witness and the registered R4.H1 problem remain open.

The separate `predictors/` replay verifies a finite machine compiling a polynomial-time image predictor into the registered experiment. It rules out witnesses with appreciable mass on bounded-period points, including idempotent functions. Its randomized selector also rules out appreciable coverage by polynomial-size lists indexed by bounded coin prefixes under the stated local-dependence hypothesis.

The identity function shows why the two checks matter. It has collision probability $2^{-n}$ and satisfies every inverse-polynomial collision test, yet returning the given image inverts it perfectly. The joint `comparison/` replay verifies that separation against the registered security clause.
