"""Decide three-dimensional perfect matching by pairwise extension.

Usage: python3 pair12.py file.json
The file contains {"n": n, "triples": [[i,j,k], ...]} with zero-based
indices. The projections are inferred from the triples. With no arguments
the checks compare against exact search and test the three-choice proof.
"""

from itertools import combinations, permutations, product
import json
from random import Random
import sys


def closure(rows):
    """Reflexive transitive closure, one bit set per reachable vertex."""
    reach = [row | (1 << i) for i, row in enumerate(rows)]
    for j, row in enumerate(reach):
        for i, mask in enumerate(reach):
            if mask & (1 << j):
                reach[i] |= row
    return reach


def live(graph):
    """Find a perfect matching and retain the edges on alternating cycles."""
    n = len(graph)
    owner = [-1] * n
    for root in range(n):
        queue = [root]
        parent = {}
        path = {}
        for i in queue:
            free = next((j for j in graph[i] if owner[j] < 0), None)
            if free is not None:
                while i != root:
                    owner[free] = i
                    free, i = path[i], parent[i]
                owner[free] = root
                break
            for j in graph[i]:
                v = owner[j]
                if v != root and v not in parent:
                    parent[v] = i
                    path[v] = j
                    queue.append(v)
        else:
            return None
    reach = closure([sum(1 << owner[j] for j in row) for row in graph])
    return [sorted(j for j in row if reach[owner[j]] & (1 << i))
            for i, row in enumerate(graph)]


def compatibility(n, triples):
    """Return None on immediate rejection, else k colour classes and edges."""
    options = [set() for _ in range(n)]
    for i, j, k in triples:
        if not (0 <= i < n and 0 <= j < n and 0 <= k < n):
            raise ValueError("Triple outside the specified parts")
        options[i].add((j, k))
    sides = [live([{p[d] for p in row} for row in options]) for d in (0, 1)]
    if None in sides:
        return None
    exceptional = [i for i in range(n) if any(len(g[i]) > 2 for g in sides)]
    ordinary = sorted(set(range(n)) - set(exceptional))

    # A literal i and its opposite i^1 represent the two choices of one bit.
    arcs = [0] * (4 * len(ordinary))

    def forbid(u, v):
        arcs[u] |= 1 << (v ^ 1)
        arcs[v] |= 1 << (u ^ 1)

    uses = [[[] for _ in range(n)] for _ in (0, 1)]
    for a, i in enumerate(ordinary):
        jbase, kbase = 4*a, 4*a + 2
        for d, (g, base) in enumerate(zip(sides, (jbase, kbase))):
            if len(g[i]) == 1:
                forbid(base+1, base+1)
            for b, col in enumerate(g[i]):
                uses[d][col].append(base+b)
        for b, j in enumerate(sides[0][i]):
            for c, k in enumerate(sides[1][i]):
                if (j, k) not in options[i]:
                    forbid(jbase+b, kbase+c)
    for side in uses:
        for col in side:
            for x, y in combinations(col, 2):
                forbid(x, y)

    reach = closure(arcs)
    if any(reach[x] & (1 << (x^1)) and reach[x^1] & (1 << x)
           for x in range(0, len(reach), 2)):
        return None

    # Choosing a column forbids every literal that would occupy it.
    # A set of assumptions is feasible exactly when no assumption reaches
    # the opposite of another one, possibly its own.
    groups = {}
    colours = []
    for i in exceptional:
        group = []
        for j, k in sorted(options[i]):
            if j not in sides[0][i] or k not in sides[1][i]:
                continue
            forbidden = reached = 0
            for x in uses[0][j] + uses[1][k]:
                forbidden |= 1 << x
                reached |= reach[x^1]
            if forbidden & reached == 0:
                v = (i, j, k)
                groups[v] = (forbidden, reached)
                group.append(v)
        if not group:
            return None
        colours.append(group)

    edges = {v: set() for v in groups}
    for u, v in combinations(groups, 2):
        if any(a == b for a, b in zip(u, v)):
            continue
        f, r = groups[u]
        g, s = groups[v]
        if not (f & s or g & r):
            edges[u].add(v)
            edges[v].add(u)
    return colours, edges


def feasible(n, triples):
    graph = compatibility(n, triples)
    if graph is None:
        return False
    colours, edges = graph

    def search(choices):
        if not choices:
            return True
        first = min(range(len(choices)), key=lambda a: len(choices[a]))
        rest = choices[:first] + choices[first+1:]
        return any(search([row & edges[v] for row in rest])
                   for v in choices[first])

    return search(list(map(set, colours)))


def verify_templates():
    """Test every labelled support with a specified diagonal through n=4."""
    total = tests = 0
    for n in range(1, 5):
        diag = {(i, i) for i in range(n)}
        extra = sorted(set(product(range(n), repeat=2)) - diag)
        perms = list(permutations(range(n)))
        for mask in range(1 << len(extra)):
            arcs = diag | {e for a, e in enumerate(extra) if mask & (1 << a)}
            pm = [p for p in perms if set(enumerate(p)) <= arcs]
            graph = [{j for i, j in arcs if i == v} for v in range(n)]
            actual = [sorted({p[i] for p in pm}) for i in range(n)]
            assert live(graph) == actual
            masks = {sum(1 << (n*i+p[i]) for i in range(n)) for p in pm}
            closed = all((x & y | y & z | x & z) in masks
                         for x, y, z in combinations(masks, 3))
            assert closed == (max(map(len, actual)) <= 2)
            total += 1

            for i in range(n):
                for j, k in combinations(sorted(set(actual[i]) - {i}), 2):
                    # Build a tree of shortest paths toward i.
                    back = {}
                    queue = [i]
                    for u in queue:
                        for v in range(n):
                            if v != i and v not in back and u in actual[v]:
                                back[v] = u
                                queue.append(v)
                    keep = diag | set(back.items()) | {(i, j), (i, k)}
                    active = [p for p in pm if set(enumerate(p)) <= keep]
                    assert len(active) == 3
                    assert max(sum(x != y for x, y in zip(p, q))
                               for p, q in combinations(active, 2)) >= 3
                    # Can separate all three states on distinct rows.
                    assert any(all(sum(q[r] == p[r] for q in active) == 1
                                   for r, p in zip(rows, active))
                               for rows in permutations((i, j, k)))
                    tests += 1
    print("Diagonal supports through four rows:", total)
    print("Two-exit restrictions checked:", tests)


def verify_solver():
    rng = Random(1213)
    tested = positive = 0
    for n in range(1, 7):
        universe = list(product(range(n), repeat=3))
        if n <= 2:
            inputs = ({e for i, e in enumerate(universe) if mask & (1 << i)}
                      for mask in range(1 << len(universe)))
        else:
            # Include sparse, dense and planted instances.
            def sample():
                density = rng.choice((0.04, 0.1, 0.2, 0.45, 0.7))
                edges = {t for t in universe if rng.random() < density}
                if rng.randrange(4) == 0:
                    edges.update((i, i, i) for i in range(n))
                return edges
            inputs = (sample() for _ in range(400))
        for triples in inputs:
            def direct(i, left, right):
                if i == n:
                    return True
                return any((i, j, k) in triples and
                           direct(i+1, left-{j}, right-{k})
                           for j in left for k in right)
            exact = direct(0, set(range(n)), set(range(n)))
            assert feasible(n, triples) == exact, (n, triples)
            positive += exact
            tested += 1
    print("Matching inputs compared with direct search:", tested)
    print("Positive instances:", positive)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        verify_templates()
        verify_solver()
    else:
        with open(sys.argv[1], encoding="utf-8") as stream:
            data = json.load(stream)
        print(json.dumps(feasible(data["n"], data["triples"])))
