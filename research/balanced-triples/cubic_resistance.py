"""Constructive bounds on the triple-gadget optimum by cubic edge-coloring resistance.

Let r be the fewest edges whose deletion permits a proper 3-edge coloring of
a simple cubic graph. Let D* be the minimum number of missing internal edges
among all triple partitions of its graph gadget. Then r <= D* <= 2r.

Extraction. Keep a column (edge,color) iff all three of its slots occur in
true element triangles. Each row can supply at most one such slot, hence
the kept columns give a proper partial edge coloring. Let B be the number
of defective triples, b the number of twin pairs outside true triangles,
and q the number of defective slots in a given column. All 2b displaced
twins lie in defective triples; the total number of defective slots is
3B-2b. A column with q>0 has 3-q good element slots: its internal triangle
cannot also occur. Discarding this column loses at most 2q good slots,
with a saving of at least 3 if q>=2.

Every induced three-vertex path has exactly one twin vertex (the slot-only
graph is a union of triangles; distinct rows have disjoint slot neighbors,
and twin partners have identical slot neighbors). Such a path is either a
star centered on that twin (S paths) or contains two adjacent slots from
one column (T paths). At most one star can use the same broken row, since
two stars would need four distinct slots of that row; thus S<=b. Each tail
uses two defective slots from one column, and no two tails can use the same
column. Discarded good slots therefore total <=2(3B-2b)-3T. There are m-b
good element slots in total for m rows. Since the graph has m/3 edges,
three times the number deleted equals b plus the number of discarded good
slots. Deletions <=2B-b-T <=2B-S-T <= D: a path costs one and every other
defective group costs at least two. Crossing triples in disconnected inputs
are included in this classification.

Construction. From a proper partial coloring, assign distinct missing colors
to all vacant half-edges at each vertex. Give each deleted edge the color
at its first endpoint. Only the other endpoint can change. Thus at most r
vertex-color rows are empty, where r here counts the deleted edges. Select
the resulting color column for every edge. Unselected slot triples remain
intact. Assign one selected slot to every nonempty twin row; send surplus
slots to empty rows. Each reassigned slot costs exactly two missing edges.

For the corresponding 4-regular edge-incidence points on N vertices, the
exact SSE is 2N+(2/3)D*. These bounds transfer a relative promise gap if a
suitable cubic resistance gap is independently established.
"""
from itertools import combinations

from cover_cubic import edge_coloring_instance
from triangle_examples import regular_cover_graph


def _groups(n, groups):
    groups = [tuple(t) for t in groups]
    if any(len(t) != 3 for t in groups) or sorted(v for t in groups for v in t) != list(range(n)):
        raise ValueError("expected a partition into triples")
    return groups


def extract_partial_coloring(vertex_count, edges, groups):
    """Return one color or None per edge and the partition's measured deficit."""
    edges = list(edges)
    m, columns = edge_coloring_instance(vertex_count, edges)
    n, links = regular_cover_graph(m, columns)
    adjacent = {tuple(sorted(e)) for e in links}
    good = [False] * (3*m)
    deficit = 0
    for group in _groups(n, groups):
        missing = sum(tuple(sorted(pair)) not in adjacent for pair in combinations(group, 2))
        deficit += missing
        slot, twin, _ = sorted(group)
        if not missing and slot < 3*m <= twin:
            good[slot] = True
    colors = [None] * len(edges)
    for j in range(m):
        if all(good[3*j:3*j+3]):
            edge, color = divmod(j, 3)
            colors[edge] = color
    return colors, deficit


def partition_from_partial_coloring(vertex_count, edges, colors):
    """Construct a full layout with deficit at most twice the number of deletions."""
    edges = list(edges)
    m, columns = edge_coloring_instance(vertex_count, edges)
    colors = list(colors)
    if len(colors) != len(edges):
        raise ValueError("expected one color or None per edge")
    free = [set(range(3)) for _ in range(vertex_count)]
    for (u,v), color in zip(edges, colors):
        if color is not None:
            if type(color) is not int or color not in free[u] or color not in free[v]:
                raise ValueError("expected a proper partial coloring")
            free[u].remove(color)
            free[v].remove(color)
    for e, (u,v) in enumerate(edges):
        if colors[e] is None:
            colors[e] = free[u].pop()
            free[v].pop()
    rows = [[] for _ in range(m)]
    groups = []
    for j, triple in enumerate(columns):
        slots = (3*j, 3*j+1, 3*j+2)
        edge, color = divmod(j, 3)
        if colors[edge] == color:
            for row, slot in zip(triple, slots):
                rows[row].append(slot)
        else:
            groups.append(slots)
    surplus = [s for hits in rows for s in hits[1:]]
    for row, hits in enumerate(rows):
        a = 3*m + 2*row
        groups.append((a, a + 1, hits[0] if hits else surplus.pop()))
    return groups
