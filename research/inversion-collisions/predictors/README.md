# Predictor and selector results for P versus NP R4.H1

[Registered step](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP.R4.H1) ·
[Catalogue source](https://github.com/lefttosolve2/open-math-agents/blob/d093b063996b4fb0ddbee6741baae5cffe0a8451/reductions/ComplexityTheory.P_ne_NP.R4.lean) ·
[Merged R4.H2 sibling](https://github.com/lefttosolve2/open-math-agents/pull/156596)

Run `./check.sh /path/to/built/formal-conjectures`. A built checkpoint at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1 is required.
The script validates the included parent Git blob
`e224d986923f151d6c19819810fe5b609425941e`, builds the modules in a temporary
directory, and treats warnings as errors. The included audit log records
the axiom checks.

## Machine translation

`ImageMachine.lean` implements the registered length, image, and coin
delimiter scanner as a three-stack finite TM2. It can output the image
alone, or a framed word containing the image and coin fields. Framing
places a `true` tag before every image bit, then a `false` delimiter,
then the raw coin suffix. The scanner's time bound is `3 * X + 2` in
the encoded input length. It only reads its registration fields and
works on arbitrary image and coin lengths.

`TM2Composition.lean` has the exact composition implementation from
the merged R4.H2 proof, lines 24–991 of Git blob
`c25dba4c10a84bdebc331d465964c4d9d54e53bc`, prefaced by a local import
and module docstring. The authors' notices and license are kept in that
file. The scanner adapts the R4.H2 tagged input translator with new
output rules and correctness proofs. See the merged sibling for
attribution to the composition sources.

## Consequences for an H1 witness

- `Predictors.lean` compiles raw bitstring polynomial-time predictors
  into the registered one-way experiment. For every fixed family of
  such predictors, the mass of outputs having a successfully predicted
  preimage anywhere in the family is negligible. An oracle selecting
  among the candidates cannot do better than this event. As a special
  case, for every fixed positive bound on orbit period, the probability
  that an output belongs to a cycle of at most that period is negligible.
  The identity has small fibres and exponential support and still fails
  the exact security clause. The source proves that every idempotent
  function fails it.
- `Selectors.lean` compiles an arbitrary verified polynomial-time
  predictor consuming the framed image and coins into the registered
  experiment. If each output in an arbitrary length-dependent event has
  conditional inversion probability at least `1/L`, the event mass is
  at most `L` times the unconditional inversion probability. A polynomial
  bound on `L` therefore forces negligible event mass. The event may
  depend on unrestricted oracles.
- `PrefixLists.lean` applies the conditioning bound to growing lists.
  If success of the indexed selector only depends on a coin prefix, all
  extensions of a successful prefix also succeed. Thus a selector whose
  prefix has polynomially many assignments has negligible probability
  that any assignment hits. The explicit specialization uses `n` random
  bits and a prefix of length `Nat.log2 n`. The selector itself must have
  a polynomial-time TM2 implementation.

These are necessary conditions for each witness. The original existential
target R4.H1 remains open. The work is separate from the sibling's proof
of total inversion under the class collapse assumption.
