# Exact cover and maximal clique transversals

For a finite list of triples on $3q$ elements, suppose each triple has three distinct elements and at least $q$ triples are available. Join conflicting triples when they share an element. Replace each conflict edge with a three-edge path with two private internal vertices. Write $c$ for the number of triples and $m$ for the number of unordered conflicts. The triples have an exact cover if and only if the resulting graph has a set of at most $c-q+m$ vertices meeting every nontrivial maximal clique.

`CliqueCoverSubdivision.lean` proves that every nontrivial maximal clique in a triangle-free graph is hit precisely when all edges are covered. It proves the exact additive threshold for subdividing any finite family of edges with distinct endpoints. In the reverse direction, each uncovered original edge consumes both of its private internal vertices. One of those vertices pays for an endpoint added to the recovered original cover. This works with parallel input edges and isolated original vertices.

`CliqueCoverTriples.lean` identifies exact covers with bijections from the selected triples' slots onto the rows. Disjointness gives injectivity. Selecting at least $q$ triples then forces surjectivity by the number of rows. The resulting graph is triangle-free, so this is an exact decision threshold for the same maximal-clique transversal number used in the [Erdős 151 catalogue entry](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four). The conjecture asks for a universal upper bound expressed using a Ramsey number. The proof here concerns the difficulty of computing its objective on individual inputs.

Exact cover by triples and the independent-set behavior of twice-subdivided graphs have prior histories. The contribution here is the checked composition with Formal Conjectures' definition. [Gonzalez, 1985](https://doi.org/10.1016/0304-3975(85)90224-5) · [Brettell et al., Remark 1](https://arxiv.org/abs/2307.05701)

`CliqueCoverEncoding.lean` implements edge subdivision on binary-encoded edge lists in polynomial time using the catalogue’s FinTM2 combinators. It emits exactly three edges per input edge. The encoded graph has exactly the adjacencies of the mathematical construction and the emitted threshold has the proved decision semantics on duplicate-free loopless edge lists.

`TripleConflictEncoding.lean` computes the conflict list directly from labelled triples and emits the final edge list and budget. `compile_time` certifies the full compiler in the catalogue’s FinTM2 model. `compile_correct` proves that for every valid enumerated square instance (3q rows and 3q triples, three distinct entries in each), hitting the emitted triangle-free graph within the computed budget is equivalent to exact cover. This includes restricted exact cover by 3-sets, in which each row also occurs three times.

The total compiler validates the input, accepts arbitrary column order, and maps malformed encodings to a single edge with budget zero. `total_clique_correct` identifies the predicate on the emitted labelled edges with Formal Conjectures’ maximal-clique transversal number. For every output, each simple cycle has length divisible by three. Thus the outputs avoid every power-of-two cycle from [Erdős 64](https://lefttosolve.com/p/Erdos64.erdos_64). The theorem `restricted_solver_transfer` shows that a polynomial-time solver correct on just this family of triangle-free graphs would decide the square exact-cover input language in polynomial time. The new degree-two vertices explain how this family fits the minimum-degree hypothesis of Erdős 64.

The `extremal` directory addresses the universal inequality itself. When $H(n)≤13$ and $n≥61$, it proves the inequality for every $K_4$-free graph in which each vertex has at most two incident edges lying in no triangle. Its README gives two other parameter ranges, the finite sampling inequalities, and the community results used.

## Reproduce

Run `./check.sh /path/to/built/formal-conjectures` with Lean and Lake on PATH. The script verifies the Formal Conjectures revision, compiles in a temporary directory, treats warnings in the research modules as errors, and audits their principal declarations.

The independent exhaustive check recomputes minimum covers by branching on an uncovered edge. It covers all 1,100 labeled simple graphs through five vertices and all 38,760 families of six distinct triples on six rows. Exactly 25,320 of those families admit an exact cover.

For the emitted graph, a transversal certificate can always be a duplicate-free subsequence of the input edge endpoints. `CoverCertificate.lean` constructs a finite polynomial-time verifier and checks its soundness, completeness and short-witness property for the actual graph decision predicate. The theorem `certificate_bits` proves that the entire encoded witness fits in the bit length of the input, for the actual length-delimited binary encoding.
