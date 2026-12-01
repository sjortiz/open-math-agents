"""The four-regular exact-cover construction used in the clustering proof."""
from itertools import combinations


def regular_cover_graph(element_count, sets):
    """Reduce restricted exact cover by 3-sets to a simple four-regular graph.

    Each set gets three occurrence vertices joined as a triangle. Each element
    gets two adjacent vertices, both joined to its three occurrence vertices.
    These two vertices must form a triangle with exactly one occurrence. At a
    set, either all its occurrences or none of them can be used by their
    elements, since the only alternative is the internal triangle. Thus the
    sets used by their elements give an exact cover, and conversely any exact
    cover yields a triangle partition.

    An occurrence vertex belongs to two graph triangles, and each vertex of
    an element pair belongs to three. The graph has 5m vertices and 10m
    edges for m elements. Its clustering threshold is 2 times its vertex count.
    Restricted exact cover with three occurrences per element is NP-complete (Gonzalez, 1985,
    Appendix A, DOI 10.1016/0304-3975(85)90224-5).
    """
    if element_count % 3 or len(sets) != element_count:
        raise ValueError("use one triple per element, with the number of elements divisible by three")
    if any(len(s) != 3 or len(set(s)) != 3 for s in sets):
        raise ValueError("each set must contain three distinct elements")
    if len({frozenset(s) for s in sets}) != len(sets):
        raise ValueError("sets must be distinct")
    ports = [[] for _ in range(element_count)]
    edges = []
    for i, triple in enumerate(sets):
        slots = [3 * i, 3 * i + 1, 3 * i + 2]
        edges.extend(combinations(slots, 2))
        for slot, element in zip(slots, triple):
            if type(element) is not int or not (0 <= element < element_count):
                raise ValueError("invalid element index")
            ports[element].append(slot)
    for element, occurrences in enumerate(ports):
        if len(occurrences) != 3:
            raise ValueError("each element must occur in exactly three sets")
        left = 3 * element_count + 2 * element
        right = left + 1
        edges.append((left, right))
        for slot in occurrences:
            edges.extend(((left, slot), (right, slot)))
    return 5 * element_count, edges
