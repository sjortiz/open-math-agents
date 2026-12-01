#!/usr/bin/env python3
"""Exhaustively compare the encoded threshold with independently optimized small inputs."""
from functools import cache
from itertools import combinations

@cache
def min_cover(edges):
    """Every vertex cover contains an endpoint of the first uncovered edge."""
    if not edges:
        return 0
    a, b = edges[0]
    return 1 + min(min_cover(tuple(e for e in edges if a not in e)),
                   min_cover(tuple(e for e in edges if b not in e)))

def subdivide(n, edges):
    result = []
    for i, (u, v) in enumerate(edges):
        a = n + 2*i
        result.extend([(u, a), (a, a+1), (v, a+1)])
    return tuple(sorted(result))

def small_graphs():
    cases = 0
    for n in range(6):
        possible = tuple(combinations(range(n),2))
        for size in range(len(possible)+1):
            for edges in combinations(possible,size):
                assert min_cover(subdivide(n,edges)) == len(edges) + min_cover(edges)
                cases += 1
            min_cover.cache_clear()
    return cases

def triple_systems():
    deck = tuple(map(frozenset,combinations(range(6),3)))
    @cache
    def target(edges):
        return min_cover(subdivide(6,edges)) <= len(edges) + 4
    count = yes = 0
    for triples in combinations(deck,6):
        edges = tuple((i,j) for i,j in combinations(range(6),2) if triples[i] & triples[j])
        exact = any(len(a | b)==6 for a,b in combinations(triples,2))
        assert target(edges) == exact
        count += 1
        yes += exact
    return count, yes

if __name__ == '__main__':
    print(f'Checked {small_graphs()} labeled simple graphs of orders zero through five.')
    cases, yes = triple_systems()
    print(f'Checked all {cases} families of six distinct triples on six rows ({yes} positive).')
