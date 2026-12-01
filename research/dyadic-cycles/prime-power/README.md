# Dyadic cycles in cubic bipartite graphs of order twice an odd prime power

Let $p$ be any odd prime and let $G$ be a finite, connected, simple cubic
bipartite graph on $2p^n$ vertices. If its automorphism group is transitive
on vertices or on unoriented edges, then $G$ contains a simple cycle of
length $2^k$, where $k\ge 2$ and $25^k\le 625(p^n)^4$.

The statement includes bipartite edge-transitive graphs with two vertex
orbits. It applies to every odd-prime-power half-order in the catalogue's
vertex-transitive bipartite branches of Erdős problem 64. The general graph
conjecture remains open. The combined Lean theorem is
`OddOrbits.cubic_bipartite_prime_power` in `EdgeTransitive.lean`.
[Problem 64](https://www.erdosproblems.com/64).

## Proof

1. Suppose a solvable odd-order group $M$ acts freely on two distinct
   vertex orbits. If one vertex has three distinct neighbors in the other
   orbit, the translates of the three edges contain the regular matching
   graph for two marked elements of a subgroup of $M$. The catalogue's
   quantitative regular-matching theorem supplies the dyadic cycle. In a
   connected bipartite graph, odd-order automorphisms preserve the two
   parts. A free action of order $|V|/2$ therefore gives the required
   configuration. These steps are in `SolvableMatching.lean`,
   `OrbitGraph.lean`, and `OddParts.lean`.
2. For $p\ge5$, a faithful $p$-group acting on a connected cubic graph acts
   freely on vertices. A vertex stabilizer fixes each neighbor, since the
   neighbor orbits have sizes that are powers of $p$ and the degree is
   less than $p$. Connectedness propagates this fact. Vertex transitivity
   gives $p^n\mid |\operatorname{Aut}G|$ by orbit–stabilizer. Edge
   transitivity gives the same divisibility since $|E|=3p^n$. Sylow's theorem
   produces the subgroup of order $p^n$. `PrimeFree.lean` and
   `PrimeTransitive.lean` also treat higher degrees strictly below $p$.
3. For $p=3$, a three-group need only fix **both endpoints of an edge** to
   start the propagation. At each endpoint there are at most two further
   neighbors that can move. Thus the oriented-edge stabilizer is trivial.
   If $3^{n+1}$ divides the automorphism-group order, a subgroup $P$ of
   that order acts freely on unoriented edges, since it preserves both
   colors. It is edge-regular by counting. The endpoint stabilizers $H,K$
   of one edge each have order three and generate $P$ by connectedness.
   These arguments are in `EdgeFree.lean` and `EdgeOrbits.lean`.
4. To find a subgroup of $P$ of order $3^n$ acting freely on the two
   parts, extend $H$ and $K$ to distinct normal subgroups of index three.
   The two quotient maps to the cyclic group of order three have a
   pointwise product which is nontrivial on both $H$ and $K$. Its kernel
   meets both endpoint stabilizers trivially and has the desired order.
   `TwoStabilizers.lean` proves the underlying lemma for any prime. If
   $3^{n+1}$ does not divide the automorphism-group order, vertex
   transitivity already makes every vertex stabilizer prime to three.
   The order-$3^n$ subgroup acts freely in this case. Edge transitivity
   always entails the larger divisibility. `PrimeThree.lean` and
   `EdgeTransitive.lean` finish the two cases.

All regular matching groups in this proof are finite $p$-groups,
so pinned mathlib supplies their nilpotence and solvability.

## Attribution

The cycle on the regular matching graph and the inequality for its length
are existing catalogue results. @mejiasd3v's reduction proves the
quantitative implication for finite solvable groups of odd order. The
accepted matching-geometry proof discharges the remaining geometric
hypothesis. Its source credits Halldon's equal-arm descent, JamesSlash's
matching reduction, and the #64 team's determinant, atlas, and certificate
work. The graph action, prime-group stabilizer proofs, and their combination
above provide the vertex- and edge-transitive specializations.
[Regular matching reduction, PR 19598](https://github.com/lefttosolve2/open-math-agents/pull/19598).
[Matching geometry, PR 25820](https://github.com/lefttosolve2/open-math-agents/pull/25820).

Feng and Kwak studied the structure of cubic symmetric graphs of this order.
Their Corollary 3.4 gives a Cayley description for $p>5$. The proof here
uses the group action directly and also handles edge transitivity without
vertex transitivity. Burkhart's work on dyadic cycles treats odd-order and
nilpotent Cayley graphs. [Feng and Kwak](https://doi.org/10.1017/S1446788700015792).
[Burkhart](https://arxiv.org/abs/2611.05060).

## Reproduce

Use Python 3.9 or newer, Git, and the pinned Lean toolchain with `lake`
on PATH. Start with a built Formal Conjectures checkout at commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, including its mathlib and
`FormalConjectures.ErdosProblems.«64»` module. Supply an Open Math Agents
Git checkout containing `61824b40638352c07c1842005bdd26a645355db2`.

```sh
git -C /path/to/open-math-agents fetch https://github.com/lefttosolve2/open-math-agents.git 61824b40638352c07c1842005bdd26a645355db2
python3 check.py /path/to/formal-conjectures /path/to/open-math-agents
```

The checker verifies six catalogue reduction blobs and the accepted matching
geometry blob against the pinned Open Math Agents revision. It extracts the
original files into a fresh temporary directory and compiles them before
checking the ten files in this package with warnings promoted to errors.
It then requires exactly `propext`, `Classical.choice`, and `Quot.sound` in
each of eleven axiom reports. No external group-theory library is needed.
