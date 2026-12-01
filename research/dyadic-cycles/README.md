# Hamiltonian paths and power-of-two cycles

Given a finite undirected simple graph $G$ with prescribed vertices $s,t$, the construction produces a finite simple graph $H$. Lean proves that $G$ has a Hamiltonian path from $s$ to $t$ if and only if $H$ contains a simple cycle of length $2^k$ for some $k\ge 2$. The statement uses Mathlib's `Walk.IsHamiltonian` and `Walk.IsCycle`. The theorem `DyadicHamilton.catalogue_conclusion_iff` spells out the existential conclusion in the pinned [Erdős 64 statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/64.lean).

## Construction and proof

Let $n=|V(G)|$ and choose the least power of two $Q$ strictly greater than $6n$. Replace each edge by a path of three edges. Join $s$ to $t$ by a fresh path of $B=Q-3(n-1)$ edges. The two-subdivision has one vertex for each input vertex and one for each oriented edge. The return path adds $B-1$ internal vertices.

Every cycle contained in the two-subdivision has length divisible by three. For each $L\ge 3$ with $3\nmid L$, the output has a simple cycle of length $L$ precisely when the input has a simple $s$-to-$t$ path of length $d$ with $L=B+3d$. The proof removes an edge of the return path and strips its remaining pendant chain, then projects the subdivided path to the input. Expanding a simple input path proves the reverse implication.

Since $d\le n-1$, every power-of-two cycle length lies in $(Q/2,Q]$. The only such power is $Q$, and it occurs precisely at $d=n-1$. The construction also covers coincident terminals under Mathlib's path convention.

## Complexity and scope

The output has exactly $n+2|E(G)|+B-1$ vertices. Lean proves $6n<Q\le12n$, along with the bound $n^2+13n$ on its vertex count. `Flat.lean` gives an isomorphism to an explicitly indexed graph. Its labels are input vertices, ordered pairs corresponding to input edges, and chain positions. `Boundary.lean` provides decidable adjacency. The output includes a chain vertex of degree exactly two, and Lean proves that its minimum degree is strictly less than three. The unrestricted recognition result therefore leaves the minimum-degree-three conjecture open.

For an $n\times n$ Boolean adjacency matrix, `gadget.py` scans the entries and emits three edges per input edge, followed by $B$ chain edges. It uses $O(n^2)$ operations on $O(\log n)$-bit labels. A cycle certificate lists distinct vertices and is verifiable in polynomial time. Prescribed-endpoint Hamiltonian path is NP-hard by splitting one vertex of an undirected Hamiltonian circuit instance into two terminals that inherit its neighbors, for input orders at least three. Together these give NP-completeness of unrestricted power-of-two-cycle recognition under the usual explicit graph encodings. The Lean theorems certify the graph equivalence, output size, and minimum-degree bound. The complexity argument uses the ordinary graph encoding and the classical hardness theorem. A TM2 time certificate for the encoder and a Lean proof of the source problem's NP-completeness are outside this package. [Karp, *Reducibility Among Combinatorial Problems* (1972)](https://doi.org/10.1007/978-1-4684-2001-2_9)

## Verification

With `lake` and `python3` on the path, run the checker against a built Formal Conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` using Lean 4.33.1.

```sh
./check.sh /path/to/formal-conjectures
```

The checker compiles the seven modules with warnings as errors and validates nine axiom reports. The printed dependencies are `propext`, `Classical.choice`, and `Quot.sound`. Lean also checks a positive and a negative two-vertex example. Python independently checks all 820 simple labeled graphs with ordered distinct terminals at orders two through four, counting the separate terminal choices as instances. Of these 182 have a Hamiltonian path. The Python checker searches cycles in its output by depth-first search.

## Source and credit

`Close.lean` reproduces `deleteCycleEdge` from the accepted Erdős 64 reduction by GitHub user `qtyan0721`, with the namespace changed. Its source file has Git blob `f78ad272ae0763ced2134b35f2f0d383509c53c8`. The checker validates the byte-for-byte excerpt against blob digest `0abaebd38c2a69a6606c3c0182a505975c5380e2`. Passing an Open Math Agents checkout containing the source blob as a second argument additionally compares the excerpt to that immutable blob. The local Lean build uses only the vendored excerpt and the pinned Formal Conjectures environment. The upstream Apache 2.0 licence and notice accompany the source. [Accepted reduction](https://github.com/lefttosolve2/open-math-agents/pull/33848)

## A positive family for Erdős 64

`line-graphs` supplies a separate Lean proof that the line graph of a finite, nonempty, simple graph of minimum degree three contains a cycle of power-of-two length. More precisely, an induced cycle of length n in the base graph gives all line-graph cycle lengths n+t for 0 ≤ t ≤ ∑(degree(v)−2), summing over its cycle vertices. Choosing the extra incident edges at each vertex supplies the intermediate lengths individually. In the graph obtained by replacing each vertex with a clique of its incident darts, the same argument on any base cycle gives lengths 2n+t. A line graph from a base graph of minimum degree three is claw-free and has minimum degree at least four. Shauger’s published result already gives existence for that claw-free class. Corollary 7 of Salehi Nowbandegani et al. also gives the cubic truncation interval 2n through 3n. This formalization records the degree-dependent intervals and explicit embeddings. [Salehi Nowbandegani et al., Sections 2–3](https://arxiv.org/abs/1109.5398)

A closed trail of length n, allowing repeated vertices, yields every cycle length from n to the number of distinct base edges incident to its vertices in any graph containing the line graph. Assigning each extra edge a single position on the trail prevents duplicate insertions. The theorem `erdos64_of_closed_trail` yields the catalogue’s cycle conclusion whenever the interval contains a power of two. The `walk_trail_spectrum` theorem takes a standard Mathlib closed walk and its trail proof. This gives the sufficiency direction of the classical characterization of cycle lengths in line graphs. [Xiong, Theorem 9.3](https://ris.utwente.nl/ws/files/253304757/thesis_L_Xiong.pdf)

The converse is also kernel-checked. For every length $L≥3$, the line graph contains an $L$-cycle exactly when the base graph has a closed trail using at most $L$ edges and touching at least $L$ distinct edges. The null trail at a high-degree vertex accounts for cycles inside a star’s line-graph clique. This is a formalization of Broersma’s characterization, with the reverse implication in `Compress.lean` and `Broersma.lean`. [Broersma’s theorem, restated in Theorem 8](https://doi.org/10.1016/j.dam.2005.05.039)

## Cubic bipartite graphs of prime-power half-order

The independent `prime-power/` replay proves the cycle conclusion when a connected cubic bipartite graph has $2p^n$ vertices for an odd prime $p$, and its automorphism group is transitive on vertices or on unoriented edges. In each case a simple cycle has length $2^k$ with $k≥2$ and $25^k≤625p^{4n}$. The proof handles $p=3$ using the endpoint stabilizers in a 3-group acting on the edges. Its checker reuses the catalogue's verified finite-group descent and matching geometry. The package includes source attribution and immutable prerequisite hashes.

The separate `odd-order/` replay connects Yawara Ishida’s formal Feit–Thompson theorem to the catalogue’s odd-order and regular-matching steps, rebuilding the external theorem against the catalogue pin. Its README lists the exact obligations and provenance.

The `hall/` replay covers all odd half-orders for connected cubic bipartite graphs with solvable automorphism group and transitivity on vertices or on unoriented edges. The vertex-transitive theorem also allows any solvable subgroup acting faithfully and transitively. The proof uses Ishida’s Hall subgroup theorem and the catalogue matching geometry. A separate checker in the same directory covers the local-orbit criterion at higher minimum degree.

## Hamiltonian cycles in line graphs

Taking the full edge count in the checked cycle-length characterization yields the Harary–Nash-Williams theorem. A line graph with at least three vertices has a Hamiltonian cycle exactly when its base graph has a closed trail whose vertices meet every edge. A zero-length trail accounts for the case where one vertex meets every edge. The files HamiltonLine.lean and HamiltonLineSupport.lean verify the equivalence for every representation allowed by the catalogue, including a base with infinitely many isolated vertices. It follows that Thomassen's exact registered conjecture is equivalent to constructing one such trail in each **finite connected simple base** whose line graph is 4-connected. This last existence claim remains open. [LeftToSolve problem](https://lefttosolve.com/p/opg-hamiltonian-cycles-in-line-graphs) · [Harary and Nash-Williams](https://doi.org/10.4153/CMB-1965-051-3)

For the full replay, run `line-graphs/check.sh /path/to/built-formal-conjectures /path/to/open-math-agents` from this directory. The second checkout supplies the registered statement at Git blob `774da3613003358fc262f08d064a65bac9178499`.
