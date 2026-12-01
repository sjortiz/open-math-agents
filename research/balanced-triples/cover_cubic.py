"""Cubic edge-coloring instances. The labeled 52-vertex graph is the published Petersen-coloring counterexample.
https://lefttosolve.com/p/PetersenColoringConjecture.petersen_coloring_conjecture
"""


def _graph(vertex_count, edges):
    if type(vertex_count) is not int or vertex_count < 0:
        raise ValueError("expected a nonnegative vertex count")
    edges = list(edges)
    incident = [[] for _ in range(vertex_count)]
    distinct = set()
    for i, (u, v) in enumerate(edges):
        if any(type(w) is not int or not 0 <= w < vertex_count for w in (u, v)):
            raise ValueError("invalid vertex")
        edge = (min(u, v), max(u, v))
        if u == v or edge in distinct:
            raise ValueError("expected a simple graph")
        distinct.add(edge)
        incident[u].append((v, i))
        incident[v].append((u, i))
    if any(len(row) != 3 for row in incident):
        raise ValueError("expected degree three at every vertex")
    return edges, incident


def edge_coloring_instance(vertex_count, edges):
    edges, _ = _graph(vertex_count, edges)
    triples = [(i, len(edges) + 3*u + c, len(edges) + 3*v + c)
               for i, (u, v) in enumerate(edges) for c in range(3)]
    return len(triples), triples


def petersen():
    outer = [(i, (i+1) % 5) for i in range(5)]
    spokes = [(i, i+5) for i in range(5)]
    inner = [(5+i, 5+(i+2) % 5) for i in range(5)]
    return 10, outer + spokes + inner


def catalogue_counterexample():
    """The exact edge order of OMA.PetersenDisproof.graphEdges in #5994.

    verify_lefttosolve.py checks list equality with the pinned Lean source.
    """
    block = [(0, 1), (1, 2), (2, 3), (0, 4), (1, 5), (2, 6), (3, 7),
             (4, 6), (5, 7), (4, 7)]

    def shifted(edges, offset):
        return [(u + offset, v + offset) for u, v in edges]

    pole = block + shifted(block, 8) + [(6, 8), (3, 16), (13, 16)]
    links = [(16, 51), (33, 51), (50, 51), (5, 17), (11, 31), (22, 34),
             (28, 48), (39, 0), (45, 14)]
    return 52, pole + shifted(pole, 17) + shifted(pole, 34) + links
