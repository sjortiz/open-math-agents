"""Disjoint-copy amplification for unrestricted Euclidean triples.

For each component i of order n_i divisible by three, assign charge
d_i = n_i minus the number of its edges retained within the global groups.
Charges sum to the global number of missing internal edges: each triple
contributes three possible edges, and cross-component pairs score zero.

The complete triples in component i contribute their missing edge counts.
A singleton fragment contributes one and a pair fragment contributes one
if adjacent, two otherwise. If d_i <= 2, there are at most two fragments;
their total size is divisible by three. Thus either there are none or they
are one pair and one singleton. Joining these into a triple retains all
their existing edges. The resulting local partition has defect <= d_i.
Consequently d_i >= min(3, OPT_i), with OPT_i the local minimum defect.

For the exact G52 gadget OPT_i=3 by g52_clustering.py. Repeating the
witness gives equality: k copies have 1170k points, 2340k coordinates,
exactly 3k minimum missing adjacencies and exact optimal SSE 2342k.
The unrestricted layout can even mix copies and attain this value.

The same lower bound applies to every uncolorable simple cubic source in
the encoding. Suppose a polynomial-time feasible algorithm always has
additive SSE error at most C*N^(1-epsilon), with 0<epsilon<=1 and N the
number of points. On an n-point gadget use k=n^t copies with fixed
integer t>(1-epsilon)/epsilon. Then C*(kn)^(1-epsilon)<2k for large n.
Colorable sources yield cost below 2kn+2k, and uncolorable sources cost
at least 2kn+2k. Small inputs can be solved exhaustively. Coordinates
stay binary with four ones per point and two per coordinate, and the
explicit matrix has polynomial size. This gives conditional additive
approximation hardness via cubic three-edge coloring. Relative gap is
1/n; this argument yields no fixed relative approximation lower bound.
"""

from fractions import Fraction
from itertools import combinations

from cover_cubic import catalogue_counterexample, edge_coloring_instance
from g52_clustering import optimum_partition
from triangle_examples import regular_cover_graph


def mixed_witness(copies):
    """Rotate one slot between exceptional triples; all other groups stay local."""
    if type(copies) is not int or copies < 1:
        raise ValueError("expected a positive integer number of copies")
    n, _ = regular_cover_graph(*edge_coloring_instance(*catalogue_counterexample()))
    template = optimum_partition()
    groups = []
    for i in range(copies):
        groups.extend(tuple(n*i + v for v in t) for t in template[:-1])
        a, b, c = template[-1]
        groups.append((n*i + a, n*i + b, n*((i+1) % copies) + c))
    return groups


def check_witness(copies, groups):
    """Compute charges and cost directly from vertex IDs in each proposed triple."""
    n, edges = regular_cover_graph(*edge_coloring_instance(*catalogue_counterexample()))
    adjacent = {tuple(sorted(edge)) for edge in edges}
    if any(len(t) != 3 for t in groups) or sorted(v for t in groups for v in t) != list(range(n*copies)):
        raise ValueError("not a partition of the repeated gadget into triples")
    charges = [n] * copies
    for group in groups:
        for a, b in combinations(group, 2):
            i, u = divmod(a, n)
            j, v = divmod(b, n)
            if i == j and tuple(sorted((u,v))) in adjacent:
                charges[i] -= 1
    sse = Fraction(copies*(4*len(edges) - 2*n) + 2*sum(charges), 3)
    return charges, sse


def check_six_vertex_graphs():
    """Independently optimize over all complete and all partial local layouts."""
    n = 6
    vertices = tuple(range(n))
    pairs = list(combinations(vertices, 2))
    bit = {e: 1 << i for i,e in enumerate(pairs)}

    def layouts(remaining, sizes):
        if not remaining:
            yield 0
            return
        v, *other = remaining
        for k in sizes:
            for partners in combinations(other, k-1):
                group = (v, *partners)
                mask = sum(bit[e] for e in combinations(group, 2))
                left = [x for x in other if x not in partners]
                for suffix in layouts(left, sizes):
                    yield mask | suffix

    complete = list(layouts(vertices, (3,)))
    partial = list(layouts(vertices, (1,2,3)))
    strict = 0
    for graph in range(1 << len(pairs)):
        local = n - max((graph & m).bit_count() for m in complete)
        relaxed = n - max((graph & m).bit_count() for m in partial)
        if relaxed < min(3,local):
            raise AssertionError((graph, local, relaxed))
        strict += relaxed < local
    return len(complete), len(partial), strict


if __name__ == "__main__":
    for k in (1, 2, 3, 16, 100):
        d, sse = check_witness(k, mixed_witness(k))
        assert d == [3]*k and sse == 2342*k
        print(f"{k} copies, {3*k} missing edges, SSE {sse}")
    full, partial, strict = check_six_vertex_graphs()
    print(f"32,768 graphs verified using {full} full and {partial} partial layouts; "
          f"{strict} graphs have smaller minimum partial charge.")
