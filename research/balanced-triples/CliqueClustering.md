# The same exact cover under two objectives

Take a regular exact-cover instance on $3q$ rows and $3q$ triples. Each triple contains three distinct rows, and each row occurs in exactly three triples. Let $m$ count the unordered pairs of intersecting triples.

The binary Euclidean points constructed in this draft admit a partition into $5q$ clusters of exactly three points with total squared error at most $30q$ if and only if the graph formed by twice subdividing every conflict edge has a maximal-clique transversal of size at most $2q+m$. If the graph exceeds its budget, every balanced partition has cost at least $30q+4/3$. Thus a strict clustering threshold of $30q+4/3$ gives the same decision.

`CliqueClustering.lean` composes the two checked reductions on the identical incidence data. Run `./check-incidence.sh /path/to/built/formal-conjectures` from this directory to check both threshold statements. The graph objective is the one in the [Erdős 151 catalogue entry](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four).

## Dense binary input

Given the columns in canonical order, `DenseClustering.matrix` emits the full list of binary coordinate rows in the catalogue’s finite Turing-machine model. Each of the $30q$ coordinates has a bit for each of the $15q$ points. The kernel proves list equality with every bit of the original Euclidean construction, including its order, before applying the $30q+4/3$ cutoff. The complexity proof is total on the encoded list of columns. The threshold theorem uses the regular exact-cover input hypotheses above. Run `./check-dense.sh /path/to/built/formal-conjectures` to check the compiler and the decision equivalence. The checker verifies the merged polynomial-time combinators by their upstream Git blobs.

The checked total compiler `totalMatrix` takes a binary-encoded list of labelled triples and $q$. It verifies the number of triples, the distinct in-range IDs and slots, and the condition of exactly three occurrences per row. All input orders are allowed. Malformed inputs yield an empty matrix with a strict zero threshold, which rejects. For well-formed inputs, its output asks for $5q$ equally sized triples and uses the integer comparison $3\operatorname{SSE}<90q+4$. The target checks that every coordinate row has the right width. `clustering_solver_transfer` composes any polynomial-time decider for this explicit balanced clustering problem with the compiler to decide restricted exact cover.

An independent finite check enumerates all 330 three-regular families of six distinct triples on six rows. It computes squared Euclidean costs from binary point coordinates and checks for a balanced partition below the strict cutoff. It agrees with direct exact cover in all 300 positive and 30 negative cases. Run `python3 check_dense_examples.py`.
