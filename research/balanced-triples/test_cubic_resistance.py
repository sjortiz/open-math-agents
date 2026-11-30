"""Independent checks of both constructive resistance bounds."""
from itertools import combinations, product
from random import Random
import unittest

from cover_cubic import catalogue_counterexample, petersen
from cubic_resistance import extract_partial_coloring, partition_from_partial_coloring
from g52_clustering import optimum_partition


def is_proper(n, edges, colors):
    used = [set() for _ in range(n)]
    for (u,v), c in zip(edges, colors):
        if c is not None:
            if not 0 <= c <= 2 or c in used[u] or c in used[v]:
                return False
            used[u].add(c)
            used[v].add(c)
    return True


class ResistanceTests(unittest.TestCase):
    def check_layout(self, n, edges, layout):
        colors, d = extract_partial_coloring(n, edges, layout)
        self.assertTrue(is_proper(n, edges, colors))
        self.assertLessEqual(colors.count(None), d)
        returned = partition_from_partial_coloring(n, edges, colors)
        _, new_d = extract_partial_coloring(n, edges, returned)
        self.assertLessEqual(new_d, 2*colors.count(None))
        return colors.count(None), d

    def test_exhaustive_k4_colorings(self):
        edges = list(combinations(range(4), 2))
        for colors in product((None,0,1,2), repeat=6):
            if is_proper(4, edges, colors):
                groups = partition_from_partial_coloring(4, edges, colors)
                _, d = self.check_layout(4, edges, groups)
                self.assertLessEqual(d, 2*colors.count(None))

    def test_g52_and_crossings(self):
        n, edges = catalogue_counterexample()
        layout = optimum_partition()
        self.assertEqual(self.check_layout(n, edges, layout), (2,3))
        rng = Random(734)
        for _ in range(100):
            layout = [list(t) for t in layout]
            a,b = rng.sample(range(len(layout)),2)
            i,j = rng.randrange(3),rng.randrange(3)
            layout[a][i],layout[b][j] = layout[b][j],layout[a][i]
            self.check_layout(n, edges, layout)
        # Two disconnected source components; scramble the actual combined gadget.
        n, edges = petersen()
        edges = edges + [(n+u,n+v) for u,v in edges]
        layout = partition_from_partial_coloring(2*n, edges, [None]*len(edges))
        slots = [v for t in layout for v in t]
        rng.shuffle(slots)
        self.check_layout(2*n, edges, list(zip(*[iter(slots)]*3)))


if __name__ == '__main__':
    unittest.main()
