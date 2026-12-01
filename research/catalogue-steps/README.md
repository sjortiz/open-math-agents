# Two registered LeftToSolve steps

Both files are independent of one another and have their own prerequisite on upstream main. Each received an accepted **local** verdict from the platform’s official checker on the catalogue’s pinned Lean toolchain.

**Order-ten projective planes.** A primitive weight-19 word supplies a specific set of 19 points. The proof reuses the incidence counts established by @avivorly and proves that every vector orthogonal to all incidence rows has even sum on this same set. The new step identifies its characteristic vector with the point coordinates of the given word and exchanges finite sums over the binary field. The registered argument still needs its separate cases ruling out the possible supports. [Exact weight-19 step](https://lefttosolve.com/p/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2.H1)

**Clique transversals on 61–63 vertices.** For a graph with no complete four-vertex subgraph and $H(n)=13$, call an edge lone if it lies in no triangle. The reduction excludes every counterexample of maximum lone-edge degree at most five at all three orders. At 62 and 63 vertices it also excludes maximum lone degree six. The remaining degree-six case has exactly 61 vertices and independence number exactly nine. The other has maximum lone degree at least seven. Both satisfy ambient maximum degree at most 12 and explicit incidence and independent-neighborhood constraints. The stronger degree exclusions use @nathanrblum-lab’s [merged incidence proof](https://github.com/lefttosolve2/open-math-agents/pull/36843). The private-neighbor exchange argument uses the classical Fajtlowicz independent-set bound. [Halldórsson and Radhakrishnan, §2.4.2](https://www.cs.helsinki.fi/njc/njc1_papers/number4/paper5.pdf)

The proof credits @TheWaler for the small Ramsey bound and @retrage for the two-independent-set argument. [Exact 61–63 vertex step](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H3.R1.H1)

Run `python3 check.py /path/to/built/formal-conjectures` with the pinned Lean toolchain on PATH. The manifest lists every prerequisite and its Git hash. An optional `--objects /path/to/open-math-agents` reuses a local repository’s immutable Git objects.

The two companion modules under `correspondence/` identify the registered exclusions with the usual order-ten projective plane and the primitive word condition in the 111-coordinate binary row span. They can be checked with `correspondence/check.sh /path/to/built/formal-conjectures`. [Lam, Thiel and Swiercz](https://doi.org/10.4153/CJM-1989-049-4)

For the two registered 64-vertex siblings, `order64/RankBounds.lean` proves the inequality whenever every vertex has at most six incident lone edges. In the sibling without a full-degree vertex in its edge-critical core, any counterexample has at most 45 nonisolated core vertices. The package credits its community dependencies and includes an independent checker.
