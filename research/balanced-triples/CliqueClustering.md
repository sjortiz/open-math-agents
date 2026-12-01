# The same exact cover under two objectives

Take a regular exact-cover instance on (3q) rows and (3q) triples. Each triple contains three distinct rows, and each row occurs in exactly three triples. Let (m) count the unordered pairs of intersecting triples.

The binary Euclidean points constructed in this draft admit a partition into (5q) clusters of exactly three points with total squared error at most (30q) if and only if the graph formed by twice subdividing every conflict edge has a maximal-clique transversal of size at most (2q+m). If the graph exceeds its budget, every balanced partition has cost at least (30q+4/3). Thus a strict clustering threshold of (30q+4/3) gives the same decision.

`CliqueClustering.lean` composes the two checked reductions on the identical incidence data. Run `./check-incidence.sh /path/to/built/formal-conjectures` from this directory to check both threshold statements. The graph objective is the one in the [Erdős 151 catalogue entry](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four).
