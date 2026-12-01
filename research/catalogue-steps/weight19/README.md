# Erdős 723 and the exterior clique partition for weight 19

The lossless reduction targets the exact registered exclusion `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2.H2`. A profile on 111 points would yield six 5-subsets and thirty-seven 3-subsets of 19 labeled points. Every pair of distinct inside points belongs to a unique one of these 43 sets. Make a graph on the 43 sets by joining disjoint ones. Its edges partition into 92 nonrepeated cliques of three types:

* two heavy rows;
* one heavy and two medium rows;
* four medium rows.

If t is the number of two-heavy cliques, then 0 ≤ t ≤ 4. Exactly 36−2t triangles and 56+t four-cliques occur. Each heavy row lies in six exterior cliques and each medium row in eight. To see the bound of four, the 6×5 inside incidences on 19 points account for at least 11 different pairs of heavy rows that intersect inside. There are just 15 pairs of heavy rows overall. The Lean proof shows that distinct two-heavy cliques give distinct remaining pairs. Counting the 36 exterior heavy incidences yields the two other clique counts.

The two new obligations rule out full completions when all heavy-row pairs meet inside and when between one and four meet outside. Both obligations remain open. The completion represents each light line by its unique inside center and a ten-element set of the 92 exterior cliques. The Lean function `evaluate` reconstructs every matrix entry. `LightGraph` proves that the light ten-sets are cliques in the disjointness graph on exterior blocks and cover every disjoint exterior pair exactly once. For each inside center they also cover exactly the exterior blocks needing a light join to that center.

`PlaneTen.A5.registered_exclusion_iff` in `ExactGraph.lean` proves the equivalence to the precise registered statement, including dual parity. The witness test applies the original plane and support checks to the reconstructed data. `A5Graph.lean` alone gives the necessary 43-row condition. Proving that the partial partition alone has no solution would be a stronger result and is not required in this reduction.

The incidence counts and matrix search are classical. Bright, Cheung, Stevens, Roy, Kotsireas and Ganesh (2021) describe the A1/A2/A5 searches and the three row classes in §2.3 and Figure 1 of [A SAT-based Resolution of Lam's Problem](https://arxiv.org/html/2012.04715#S2.SS3). The paper’s A5 search also uses light-row constraints (§3.3). This package formalizes how a full completion is encoded by these graph data, in both directions. It does not replay the published SAT certificates. The profile is from @avivorly and the exact parity-exclusion parent from @Baelfur, [registered reduction #119314](https://github.com/lefttosolve2/open-math-agents/pull/119314).

`SecantParity.lean` independently proves that the two registered profile exclusions, with and without the dual checks, are equivalent. The 37 medium rows sum over the binary field to the indicator of the 19 points, by their local incidence counts. This identity needs only the point counts.

Run `./check.sh /path/to/built-formal-conjectures /path/to/open-math-agents`. The checker obtains four immutable prerequisite blobs from upstream open-math-agents revision `892bd6237a4acf5f6010e16cb2ce08862dd75f19` and compiles all new modules under Lean 4.33.1. The canonical reduction is in the root reductions directory.
