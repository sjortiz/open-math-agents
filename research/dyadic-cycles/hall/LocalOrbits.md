# Dyadic cycles from solvable transitive groups

Let a finite solvable group act faithfully and transitively by automorphisms
on a connected bipartite graph with $2m$ vertices, where $m$ is odd.
Suppose the degree is at least three. For each adjacent pair $u,v$,
consider the orbit of $v$ under the stabilizer of $u$. If each such
orbit has size smaller than every prime factor of $m$, then the graph
contains a simple cycle of length $2^k$, where $k\ge2$ and
$25^k\le625m^4$. This is `OddOrbits.hall_local` in `HallGraph.lean`.
The transitive group can be any subgroup of the automorphism group.

The package proves two concrete consequences for connected vertex-transitive
cubic bipartite graphs with solvable automorphism group.

* If the graph's automorphism group has more than one orbit on directed
  edges, every odd half-order $m$ qualifies, by `OddOrbits.hall_nonarc`.
* If $m$ is relatively prime to six, the graph may be arc-transitive.
  This is `OddOrbits.cubic_solvable_coprime_six`. The more general
  `OddOrbits.hall_large_primes` applies whenever each prime divisor of
  the half-order is larger than every vertex degree and a solvable
  transitive subgroup is available.

These families include composite half-orders with distinct prime divisors.
They restrict the bipartite vertex-transitive branches of Erdős–Gyárfás.
[Problem 64](https://www.erdosproblems.com/64).

## Proof and attribution

Take a Hall subgroup $H$ for the set of primes dividing $m$. Its
order is odd and its index is relatively prime to $m$. Vertex
transitivity and orbit–stabilizer show that $m$ divides the ambient
group order and therefore divides $|H|$.

A stabilizer in $H$ fixing a vertex has singleton orbits on its
neighbors. Otherwise some prime divisor of such an orbit would divide
$|H|$, but exceed the size of the entire local orbit. Connectedness
propagates the fixed points to every vertex. Faithfulness now shows that
$H$ acts freely. Consequently $|H|\le 2m$, and since $|H|$ is an odd
multiple of $m$, equality $|H|=m$ follows. The odd group preserves both
color classes and acts regularly on each. Translating three edges incident
at a vertex gives a regular matching graph for a solvable subgroup.
The catalogue theorem produces the stated cycle and quantitative bound.

Yawara Ishida's Lean formalization supplies Hall subgroup existence in
solvable groups. The required transitive import closure consists of
fifteen source modules from his project. The catalogue's regular-matching
bound and matching geometry are prior results. The accepted sources
credit @mejiasd3v, Halldon's equal-arm descent, JamesSlash's matching
reduction, and the Erdős 64 team.
[Ishida's Hall theorem](https://github.com/yawara/odd-order/blob/20a6fccbb63c0b138acda9f7fafd798c42f9441b/OddOrder/Isaacs/Ch03_SplitExtensions/Basic.lean).
[Regular-matching reduction](https://github.com/lefttosolve2/open-math-agents/pull/19598).
[Matching geometry](https://github.com/lefttosolve2/open-math-agents/pull/25820).

## Reproduce

Use a built Formal Conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with mathlib and the Erdős 64
module, Python 3.9 or later, Git and the pinned toolchain's `lake` on PATH.
The checker extracts the fifteen Ishida modules and seven catalogue blobs
from immutable Git objects, compiles them into a fresh temporary directory,
strictly compiles the five supplied sources, and checks nine axiom reports.

```sh
git clone https://github.com/yawara/odd-order.git /path/to/odd-order
git -C /path/to/odd-order fetch origin 20a6fccbb63c0b138acda9f7fafd798c42f9441b
git -C /path/to/open-math-agents fetch https://github.com/lefttosolve2/open-math-agents.git 61824b40638352c07c1842005bdd26a645355db2
python3 check_local.py /path/to/formal-conjectures /path/to/open-math-agents /path/to/odd-order
```

All nine reports must list exactly `propext`, `Classical.choice`, and
`Quot.sound`.
