# Four-point diameter and affine dependence

Run `./check.sh /path/to/built/formal-conjectures` with Formal Conjectures
at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1. The
script reads the immutable Erdős 99 statement from the pinned Git tree and
builds it and the checked source in a temporary directory. The upstream
open conjecture emits its expected placeholder warning. The new module
treats warnings as errors and audits its axioms.

`Erdos99.affineDependent_separation_bound` proves that for an affinely
dependent family of `n` unit-separated points in a real inner product space,
a uniform upper bound `D` on squared distances satisfies `n ≤ (n − 2) D`.
The positive and negative parts of an affine dependence have equal mass and
equal weighted vector sums. Expanding squared distances relates the two
within-part sums to their cross-part sum. Separation bounds the cross-part
sum from below, and Cauchy–Schwarz bounds the diagonal weight omitted from
the within-part sums.

`Erdos99.sqrtTwo_le_diameter_of_four` applies this to every planar
unit-separated set of at least four points. `Erdos99.four_point_optimum`
checks the square of side length 1. Its diameter is √2, its unit-distance
graph has no triangle, and it minimizes the exact Formal Conjectures
objective among four-point sets.

The equality case determines every four-point minimizer. The theorem
`Erdos99.four_point_optimum_distances` partitions its points into two pairs.
The within-pair distances are √2 and the four cross-pair distances are 1.
The corresponding unit-distance graph is a 4-cycle. In particular,
`Erdos99.four_point_optimum_noTriangle` rules out a unit equilateral
triangle in every four-point minimizer. The eventual claim still requires
the large-size regime.

The optimality of the square is a classical result. See Fodor,
[Bound for the minimal diameter of nine coplanar congruent disks](https://ac.inf.elte.hu/Vol_025_2005/doi/025_25.pdf#page=3),
p. 27.
