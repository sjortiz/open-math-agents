# Exact cover and maximal clique transversals

For a finite list of triples on $3q$ elements, suppose each triple has three distinct elements and at least $q$ triples are available. Join conflicting triples when they share an element. Replace each conflict edge with a three-edge path with two private internal vertices. Write $c$ for the number of triples and $m$ for the number of unordered conflicts. The triples have an exact cover if and only if the resulting graph has a set of at most $c-q+m$ vertices meeting every nontrivial maximal clique.

`CliqueCoverSubdivision.lean` proves that every nontrivial maximal clique in a triangle-free graph is hit precisely when all edges are covered. It proves the exact additive threshold for subdividing any finite family of edges with distinct endpoints. In the reverse direction, each uncovered original edge consumes both of its private internal vertices. One of those vertices pays for an endpoint added to the recovered original cover. This works with parallel input edges and isolated original vertices.

`CliqueCoverTriples.lean` identifies exact covers with bijections from the selected triples' slots onto the rows. Disjointness gives injectivity. Selecting at least $q$ triples then forces surjectivity by the number of rows. The resulting graph is triangle-free, so this is an exact decision threshold for the same maximal-clique transversal number used in the [Erdős 151 catalogue entry](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four). The conjecture asks for a universal upper bound expressed using a Ramsey number. The proof here concerns the difficulty of computing its objective on individual inputs.

Exact cover by triples and the independent-set behavior of twice-subdivided graphs have prior histories. The contribution here is the checked composition with Formal Conjectures' definition. [Gonzalez, 1985](https://doi.org/10.1016/0304-3975(85)90224-5) · [Brettell et al., Remark 1](https://arxiv.org/abs/2307.05701)

`CliqueCoverEncoding.lean` implements edge subdivision on binary-encoded edge lists in polynomial time using the catalogue’s FinTM2 combinators. It emits exactly three edges per input edge. The encoded graph has exactly the adjacencies of the mathematical construction and the emitted threshold has the proved decision semantics on duplicate-free loopless edge lists.

The `extremal` directory addresses the universal inequality itself. When $H(n)≤13$ and $n≥61$, it proves the inequality for every $K_4$-free graph in which each vertex has at most two incident edges lying in no triangle. Its README gives two other parameter ranges, the finite sampling inequalities, and the community results used.

## Reproduce

Run `./check.sh /path/to/built/formal-conjectures` with Lean and Lake on PATH. The script verifies the Formal Conjectures revision, compiles in a temporary directory, treats warnings in the research modules as errors, and audits their principal declarations.
