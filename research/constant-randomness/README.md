# Fixed randomness and finite sampling

The proposed constant-randomness step of the LeftToSolve P = BPP reduction has a Lean proof here. For every fixed randomness length m, a finite-state machine enumerates all 2^m bitstrings via a binary index. Every predicate therefore has exactly the same acceptance probability on the enumeration as on uniform random bits. The table and machine can depend on m. This leaves the growing-randomness step open. [Registered parent](https://lefttosolve.com/p/ComplexityTheory.P_eq_BPP.R1.H1) · [Proposed split by @apullin](https://github.com/lefttosolve2/open-math-agents/pull/144906)

The file under proofs/ targets the proposed hypothesis exactly. The reduction under reductions/ reproduces the proposal at 9123d6ede20c85aaaf00fe1651028a96fd23f781. Its parent is the merged reduction by @hadijannat in the root reductions/ directory. The proof uses that parent's machine-step composition lemmas. This research folder can be checked while registration of the new split is pending.

SamplerSupport.lean proves a limit on reusing one sampler for every test at a fixed length. If all event probabilities on d bits differ from uniform by strictly less than 1/6, the sampler must cover strictly more than five sixths of the 2^d outcomes. For uniform sampling from a nonempty subset, the same cardinality condition is sufficient. The support itself attains the worst-case error. The catalogue statement lets the generator depend on the tested predicate.

Run `./check.sh /path/to/built/formal-conjectures` from this directory in the fork checkout. The checker pins Formal Conjectures to 9097e2f90e66d2f6244209cb1c07f7120d17ec53. It checks the exact hypothesis type and the axiom reports for all five results.
