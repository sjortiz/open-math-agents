"""Build the flat graph from a zero-indexed adjacency matrix and prescribed terminals.

Vertex labels match the tags of DyadicHamilton.flatGadget. The Lean theorem
establishes equivalence for the mathematical graph. The checker below tests
this Python implementation independently on every graph of orders 2 to 4.
"""
from itertools import combinations, permutations


def build(matrix, s, t):
    n = len(matrix)
    if not (0 <= s < n and 0 <= t < n):
        raise ValueError("terminal outside the vertex set")
    if any(len(row) != n for row in matrix):
        raise ValueError("matrix must be square")
    if any(matrix[i][i] or matrix[i][j] != matrix[j][i]
           for i in range(n) for j in range(n)):
        raise ValueError("matrix must describe a simple undirected graph")

    q = 1 << (6 * n).bit_length()
    m = q - 3 * (n - 1) - 1
    labels = [("old", i) for i in range(n)]
    edges = []
    for i, j in combinations(range(n), 2):
        if matrix[i][j]:
            a = len(labels)
            labels.extend([("dart", i, j), ("dart", j, i)])
            edges.extend([(i, a), (a, a + 1), (a + 1, j)])
    tip = len(labels)
    labels.extend(("chain", i) for i in range(m))
    edges.extend((tip + i, tip + i + 1) for i in range(m - 1))
    edges.extend([(s, tip + m - 1), (tip, t)])
    return labels, edges


def has_dyadic_cycle(labels, edges):
    neighbors = [set() for _ in labels]
    for a, b in edges:
        assert a != b and b not in neighbors[a]
        neighbors[a].add(b)
        neighbors[b].add(a)

    def search(root, current, used):
        length = len(used)
        if length >= 4 and length & (length - 1) == 0 and root in neighbors[current]:
            return True
        for v in neighbors[current]:
            if v > root and v not in used:
                used.add(v)
                if search(root, v, used):
                    return True
                used.remove(v)
        return False

    return any(search(i, i, {i}) for i in range(len(labels)))


def check():
    total = positive = 0
    for n in range(2, 5):
        pairs = list(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            matrix = [[False] * n for _ in range(n)]
            for i, (a, b) in enumerate(pairs):
                matrix[a][b] = matrix[b][a] = bool((bits >> i) & 1)
            for s, t in permutations(range(n), 2):
                middle = [v for v in range(n) if v not in {s, t}]
                expected = any(all(matrix[a][b] for a, b in zip(path, path[1:]))
                               for order in permutations(middle)
                               for path in [(s, *order, t)])
                labels, edges = build(matrix, s, t)
                assert has_dyadic_cycle(labels, edges) == expected, (n, bits, s, t)
                total += 1
                positive += expected
    print(f"Checked {total} labeled instances, including {positive} positive cases.")


if __name__ == "__main__":
    check()
