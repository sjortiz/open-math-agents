# Order-ten projective-plane correspondence

Run `./check.sh /path/to/built/formal-conjectures` with Formal Conjectures
at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1. The
script compiles the included catalogue prerequisites in a temporary directory and
checks the two correspondence modules with warnings treated as errors.

- `Incidence.lean` proves the equivalence of the actual registered order-ten
  exclusion and the geometric exclusion of a Mathlib projective plane of order ten
  on 111 points and 111 lines. It constructs an incidence model from the Boolean
  matrix, including the nondegeneracy and general-position witnesses. The
  reverse direction uses the registered `incidence_of_order` theorem.
- `Parity.lean` removes the extra coordinate of the actual registered binary
  code while preserving exactly the weight and all additive decompositions
  in the primitive weight-nineteen exclusion. The extra coordinate is the
  parity of the 111 point coordinates because every incidence row has 11 ones.

Lam, Thiel and Swiercz report the geometric nonexistence result in
§3, p. 1119. Their §2, p. 1117, gives the same four incidence-matrix
conditions as the catalogue, with uniqueness of a common point or line
expressed as an inner product of one. The binary row span appears on p. 1118.
[The Non-Existence of Finite Projective Planes of Order 10](https://doi.org/10.4153/CJM-1989-049-4).
Bright, Cheung, Stevens, Roy, Kotsireas and Ganesh rechecked the finite
weight-nineteen searches with SAT certificates. Their incidence and row-space
formulations are described in
[Sections 2.2–2.3 of A SAT-based Resolution of Lam's Problem](https://arxiv.org/html/2012.04715#S2.SS3).
The modules certify the mathematical formulation bridges. The certificate
encoding and replay remain separate work.

The included registered prerequisites are preserved as upstream Git blobs
`719ee757854983d59b39a3a7012b27d52cd341ea` (R1) and
`91635346b392626dd887da90b602d902365bed93` (R1.H2.R2).
