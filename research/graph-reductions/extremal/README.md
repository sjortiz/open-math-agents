# Finite clique-transversal bounds for Erdős 151

These partial results concern the minimum number of vertices meeting every inclusion-maximal clique of size at least two. A lone edge is an edge in no triangle.

## Results

- `CliqueLoneDegree.erdos151_bounded_lone` proves the original inequality when H(n) ≤ 13 and at least one profile holds. The profiles are n ≥ 58 with maximum lone degree 1, n ≥ 61 with maximum lone degree 2, and n ≥ 68 with maximum lone degree 4. The stronger degree-two range is proved by `degree_two_from_61`. Its auxiliary theorem `independent_six` finds six independent vertices in any 41-set of a K4-free graph with maximum degree at most 12 using a two-step walk count. Each lone-degree condition is an upper bound. None requires a bound on the ambient degree.
- `CliqueSampling.book_sampling` groups cliques sharing a fixed nonempty anchor. Sampling exactly s vertices charges at most one deletion if that sample contains the anchor and at least one of its pages. The exact count of activated samples for an anchor of size a with d disjoint pages is C(n−a,s−a)−C(n−a−d,s−a).
- `CliqueSampling.pair_corrected` packs disjoint pairs of edge-sharing triangles. For p pairs and u unpaired triangles, the total triangle count is 2p+u and 3u ≤ |E|. Each pair saves C(n−4,s−4) deletions in the sum over all s-subsets. At n=64, a graph with transversal number ≥52 requires 62L+15T≥4596, where L counts lone edges and T counts triangles. If Δ≤12 and L=0, the pair estimate requires T≥330. The lone-degree theorem excludes this last case outright.
- The open 61–63 leaf requires the bound for every K4-free graph with H(n)=13. Its two 64-vertex siblings impose an edge-minimal unsplittable core and allow arbitrary lone degree. The proved profiles exclude subclasses of these leaves.

## Sources and verification

The project pins formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The import uses the actual upstream definition of H(n) and of clique-transversal number. Run `./check.sh /path/to/built/formal-conjectures` against that checkout. The runner compiles into a temporary directory and treats warnings as errors. The printed axiom audits contain only propext, Classical.choice, and Quot.sound.

The finite R(4,4) ≤ 18 proof in CliqueRamseyTools is extracted from @TheWaler's [Ramsey reduction, PR 2167](https://github.com/lefttosolve2/open-math-agents/pull/2167). The two-independent-set criterion in CliqueLoneDegree is adapted from @retrage's [Erdős 151 reduction, PR 56431](https://github.com/lefttosolve2/open-math-agents/pull/56431). The uniform sampling calculation is related to @apocsupply's community note 886953 on independent Bernoulli sampling and deleting one vertex per sampled triangle or lone edge. The calculations here use fixed-size sampling and account jointly for shared deletions.
