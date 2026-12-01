# Four and six perfect matchings beyond Petersen colorings

For every natural number $r$ there is a connected, simple, bridgeless cubic graph on exactly $52+4r$ vertices that admits no Petersen coloring. It has six perfect matchings covering each edge exactly twice and four perfect matchings covering every edge. One designated edge of the four-cover has multiplicity one. The theorem is `G52Matching.residual_family_four_six` in `FourSixFamily.lean`.

The exact catalogue target `BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R3.H2` asks for the six matchings on **every** bridgeless cubic graph without a Petersen coloring. The family above lies in that residual. A second result, `G52Matching.residual_iff`, proves that the residual can be restricted to graphs that also have no coloring by the explicit 52-vertex graph. The unrestricted residual is open.
[Catalogue target](https://lefttosolve.com/p/BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R3.H2).

## Construction

The base is Goedgebeur, Jooken, Máčajová, Mattiolo, Mazzuoccolo and Ulyanov's 52-vertex counterexample, with precisely the edge order of the merged catalogue disproof by @AkiRA-COM-FP. `G52Matching.lean` supplies six matching tables on those vertices and uses the disproof's public finite obstruction to exclude every Petersen coloring on that particular graph. `G52Connected.lean` checks paths to a common vertex using the merged path verifier. Perfect matching covers of this base graph have also been published. The six matchings here were found independently by a SAT search and checked as vertex partner tables. `G52Four.lean` checks a separate four-matching certificate, translated from the integer masks below in the original zero-based edge order.
[Counterexample construction](https://arxiv.org/abs/2608.10028). [Merged Lean obstruction](https://github.com/lefttosolve2/open-math-agents/blob/61824b40638352c07c1842005bdd26a645355db2/proofs/PetersenColoringConjecture.petersen_coloring_conjecture.lean). [Published covering certificates](https://zenodo.org/records/22836612).

```text
11833955095130546768138
24948672062307539477025
265448827756378414666260
290444719697741950227650
```

For the induction, remove a marked edge $ab$ from the current graph and the edge $01$ from a fresh $K_4$. Insert $a0$ and $b1$ and mark the opposite internal edge $23$ for the next iteration.

* **Matching covers.** Reindex the two matching families so that the same indices cover the two removed edges. Each matched pair is replaced with the corresponding two cut edges. Every old edge keeps its multiplicity and both new edges receive the marked multiplicity. This works for arbitrary indexed families and arbitrary marked multiplicities (`StarMatching.splice_profile`). The uniform version is `StarMatching.splice_cover`. The four-cover on $K_4$ repeats one of its three perfect matchings, chosen to match either multiplicity one or two (`StarMatching.splice_four_K4`).
* **Petersen obstruction.** Every perfect matching uses both or neither of the two edges leaving an even vertex set. With exactly one crossing, the even side minus its matched endpoint would have a perfect matching on an odd number of vertices. The six concrete matchings from the merged Petersen certificate distinguish its fifteen edges. Their pullbacks therefore force both cut edges to receive the same Petersen color. Putting this color on the removed edge recovers a Petersen coloring of the preceding graph (`StarMatching.restrict_petersen`).
* **Graph hypotheses.** A uniform matching cover of size $k$ and multiplicity $m$ forces $m\deg(v)=k$ at each vertex. When $0<m<k$, each edge occurs in one matching and is absent in another, so it cannot be a bridge. Connectedness follows from connectedness of each factor after deleting its marked nonbridge edge.

`StarMatching.lift_cover` generalizes the merged Petersen-specific matching pullback to arbitrary finite targets. The six particular matchings on the Petersen graph come from @sjortiz's merged reduction and base proof. The new finite check that their incidence signatures distinguish all edges is appended to the upstream file solely to access its private table definitions. The checker verifies the original file's Git blob before adding that check.
[Merged Petersen reduction and six matchings, PR 162972](https://github.com/lefttosolve2/open-math-agents/pull/162972).

Two-edge-cut matching synchronization is a standard reduction technique. Máčajová and Mazzuoccolo proved the stronger mathematical reduction of the full Berge–Fulkerson conjecture to cyclically five-edge-connected snarks. The two-edge sums above supply positive instances of the non-Petersen-colourable residual.
[Máčajová and Mazzuoccolo](https://iris.univr.it/retrieve/e14ff6e5-5cce-0209-e053-6605fe0ad24c/macajova_mazzuoccolo_r.pdf).

## Reproduce

Use Python 3, Git, and `lake` on PATH. The Formal Conjectures checkout must be built at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, including the two Wikipedia modules for Petersen coloring and Berge–Fulkerson. Supply an Open Math Agents Git checkout containing `61824b40638352c07c1842005bdd26a645355db2`.

```sh
git -C /path/to/open-math-agents fetch https://github.com/lefttosolve2/open-math-agents.git 61824b40638352c07c1842005bdd26a645355db2
python3 check.py /path/to/formal-conjectures /path/to/open-math-agents
```

The checker extracts four immutable upstream files into a temporary directory, builds the supplied Lean modules with warnings promoted to errors, and verifies every declaration in its audit manifest. Only `propext`, `Classical.choice`, and `Quot.sound` are accepted. The replay uses the finite Lean tables and needs no SAT solver.

## Berge and Fan–Raspaud witnesses

`FamilyVariants.lean` proves the conclusions of both catalogue variants on each connected family member of order 52+4n. The five-cover repeats one of the four matchings. For the triple, the four matching incidences at each cubic vertex must cover its three incident edges, so each edge occurs at most twice. Any three distinct indices therefore have empty common intersection. The general counting lemma is in `FourConsequences.lean`.
