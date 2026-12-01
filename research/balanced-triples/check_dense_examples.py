"""Compare exact cover and the explicit Euclidean decision on all regular six-triple families."""

from collections import Counter
from functools import cache
from itertools import combinations


def incidence_vectors(columns):
    slots = [(column, slot) for column in range(len(columns)) for slot in range(3)]
    left = [(row, 3) for row in range(len(columns))]
    right = [(row, 4) for row in range(len(columns))]
    points = slots + left + right
    edges = [(point, (point[0], (point[1] + 1) % 3)) for point in slots]
    for twins in (left, right):
        edges.extend((point, twins[columns[point[0]][point[1]]]) for point in slots)
    edges.extend(zip(left, right))
    vectors = {point: 0 for point in points}
    for index, (a, b) in enumerate(edges):
        vectors[a] |= 1 << index
        vectors[b] |= 1 << index
    assert all(vector.bit_count() == 4 for vector in vectors.values())
    return list(vectors.values())


def below_cut(vectors):
    # Three times the SSE of a triple is the sum of its three squared pair distances.
    # For binary coordinates, each squared pair distance is a Hamming distance.
    by_point = [[] for _ in vectors]
    for a, b, c in combinations(range(len(vectors)), 3):
        pairs = ((a, b), (a, c), (b, c))
        cost = sum((vectors[i] ^ vectors[j]).bit_count() for i, j in pairs)
        excess = cost - 18
        assert excess >= 0
        if excess < 4:
            mask = (1 << a) | (1 << b) | (1 << c)
            for i in (a, b, c):
                by_point[i].append((mask, excess))

    @cache
    def feasible(remaining, allowance):
        if remaining == 0:
            return True
        first = (remaining & -remaining).bit_length() - 1
        for mask, cost in by_point[first]:
            if cost <= allowance and mask & remaining == mask:
                if feasible(remaining ^ mask, allowance - cost):
                    return True
        return False

    # Strict scaled bound 90q+4 with 5q clusters of baseline 18 each.
    return feasible((1 << len(vectors)) - 1, 3)


def main():
    triples = list(combinations(range(6), 3))
    tested = positive = 0
    for columns in combinations(triples, 6):
        counts = Counter(row for triple in columns for row in triple)
        if any(counts[row] != 3 for row in range(6)):
            continue
        cover = any(set(a).isdisjoint(b) for a, b in combinations(columns, 2))
        cluster = below_cut(incidence_vectors(columns))
        if cover != cluster:
            raise AssertionError((columns, cover, cluster))
        tested += 1
        positive += cover
    assert (tested, positive) == (330, 300)
    print(f"All {tested} regular families agree: {positive} positive and {tested-positive} negative.")


if __name__ == "__main__":
    main()
