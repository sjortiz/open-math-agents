"""Certify the optimum of the 1,170-point G52 balanced-clustering instance.

Use the edge-coloring exact cover followed by the four-regular graph gadget.
Call an adjacency missing when two vertices share a group of size three but
are not joined in the gadget. G52 has no proper three-edge coloring, so a
partition with no missing adjacencies is impossible.

Every triangle has either zero element vertices or the two twins of one
element. Every induced three-vertex path has exactly one element vertex:
among slots alone, the edges are disjoint triangles, and two element
vertices are either twins with identical slot neighbors or have disjoint
slot neighbors and no mutual edge. Three element vertices have at most one
edge. Because the total number of element vertices is even, one path with
all other groups triangles is impossible.

For two missing adjacencies, there are two possibilities.

* Two induced paths split the same pair of twins, as no other group can
  split a pair. Each path has at least one slot of their element. At least
  one path contains adjacent slots: otherwise the two paths would use four
  distinct slots of that element, which has only three. Make a true
  triangle from the twins and a slot of their element in the other path.
  The three remaining slots still contain the adjacent pair. This yields
  a partition with just one exceptional group, unless it is already an
  all-triangle partition.
* In a single group with just one adjacency, either two vertices are twins
  and their slot belongs to a different element, or all three vertices are
  slots. In the first case, choose the sets whose slots are used outside
  their own slot triangles. This hits every row once, except one missing
  row and one repeated row. In the second case, the same choice hits every
  row at least once, with exactly three surplus hits. These surplus hits
  are exactly the exceptional slots. Two slots come from one set (the
  adjacent pair). Deselect that set. This cancels two surplus hits and
  leaves at most one missing row and one repeated row. In both cases, the
  rule selects whole sets because a slot not in an element or exceptional
  group must belong to its own internal slot triangle.

A single row substitution in the edge-coloring encoding is impossible.
There are exactly as many selected sets as source edges, since each set
covers three rows. Each set hits one edge row, so the missing and repeated
rows must both be edge rows or both vertex-color rows. If they are edge
rows, every vertex sees three hits across its color rows. The doubled edge
must therefore have exactly the same endpoints as the omitted edge,
impossible for distinct edges in a simple graph. If they are vertex-color
rows, each edge has a unique color and each vertex still sees three hits,
so the two rows must belong to one vertex. They have different colors.
Each color contributes an even number of vertex hits, two per colored
edge, whereas a single missing or repeated hit would change the even
baseline (a cubic graph has an even number of vertices) to odd.

This lower bound applies to the encoding of every uncolorable simple cubic
graph. Colorable graphs attain the all-triangle cost of 2N for N points,
whereas an uncolorable graph has cost at least 2N + 2. Consequently a
polynomial-time algorithm that always returns a feasible partition with
additive error strictly below two on this binary family would decide cubic
three-edge-colorability (Holyer, https://doi.org/10.1137/0210055).

The explicit selection below
gives exactly three missing adjacencies. For edge-incidence points, every
missing adjacency adds 2/3 to the all-triangle threshold: the squared
distance increases by two and the within-triplet cost is one third of the
sum of squared pair distances.
"""

from fractions import Fraction
from itertools import combinations

from cover_cubic import catalogue_counterexample, edge_coloring_instance
from triangle_examples import regular_cover_graph


# One color per edge in catalogue_counterexample() order. Edge 72 has an
# additional selected color, so these choices cover all rows with three surplus hits.
_EDGE_COLORS = (
    0, 1, 2, 2, 2, 0, 1, 1, 2, 0, 1, 2, 1, 0, 0, 0, 0, 2, 2, 1,
    2, 0, 1, 2, 0, 2, 2, 1, 1, 0, 0, 2, 1, 0, 2, 0, 1, 1, 1, 1,
    0, 0, 2, 2, 1, 2, 2, 1, 2, 1, 0, 0, 1, 2, 2, 0, 2, 1, 2, 0,
    0, 0, 0, 1, 1, 2, 1, 0, 2, 2, 0, 1, 0, 2, 0, 2, 1, 1,
)
_EXTRA_COLUMN = 3 * 72 + 1


def optimum_partition():
    """Generate the optimal partition as tuples of zero-based gadget vertices."""
    element_count, sets = edge_coloring_instance(*catalogue_counterexample())
    occurrences = [[] for _ in range(element_count)]
    groups = []
    surplus = []
    for index, rows in enumerate(sets):
        slots = tuple(range(3 * index, 3 * index + 3))
        edge, color = divmod(index, 3)
        if color == _EDGE_COLORS[edge] or index == _EXTRA_COLUMN:
            for row, slot in zip(rows, slots):
                occurrences[row].append(slot)
        else:
            groups.append(slots)
    for row, slots in enumerate(occurrences):
        if not slots:
            raise ValueError("the selection does not cover every row")
        left = 3 * element_count + 2 * row
        groups.append((left, left + 1, slots[0]))
        surplus.extend(slots[1:])
    groups.append(tuple(surplus))
    return tuple(groups)


def check_partition(groups):
    """Verify the partition and return its missing adjacency count and exact SSE."""
    groups = tuple(tuple(group) for group in groups)
    vertex_count, edges = regular_cover_graph(
        *edge_coloring_instance(*catalogue_counterexample())
    )
    if any(len(group) != 3 for group in groups):
        raise ValueError("every group must contain three vertices")
    if sorted(v for group in groups for v in group) != list(range(vertex_count)):
        raise ValueError("the groups must partition the gadget vertices")
    adjacencies = {frozenset(edge) for edge in edges}
    missing = sum(frozenset(pair) not in adjacencies
                  for group in groups for pair in combinations(group, 2))
    cost = Fraction(4 * len(edges) - 2 * vertex_count + 2 * missing, 3)
    return missing, cost


if __name__ == "__main__":
    partition = optimum_partition()
    missing, cost = check_partition(partition)
    if (missing, cost) != (3, 2342):
        raise AssertionError("the witness did not attain the proved lower bound")
    print(f"{len(partition)} triples, {missing} missing adjacencies, optimum SSE {cost}")
