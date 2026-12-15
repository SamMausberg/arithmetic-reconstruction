#!/usr/bin/env python3
"""Small exhaustive checks of the rank reductions for graphs and lists.

Keep fields16.py in the same directory. No third-party dependencies.
"""
from itertools import combinations, product
from random import Random
from fields16 import Field


def cover(v, edges):
    return min(mask.bit_count() for mask in range(1 << v)
               if all(mask & (1 << i | 1 << j) for i, j in edges))


def dag(F, v, edges):
    n = v + 2*len(edges)
    infinity = F.q
    A = [[0]*n for _ in range(n)]
    for e, (i, j) in enumerate(edges):
        p = v + e
        q = p + len(edges)
        A[p][j] = A[q][p] = A[q][i] = A[q][j] = 1
    unit = [[int(i == j) for j in range(n)] for i in range(n)]
    rows = [[row[:i] + [x] + row[i+1:] for x in F.el] + [unit[i]]
            for i, row in enumerate(A)]
    finite = projective = n
    checks = 0
    for d in product(range(F.q+1), repeat=n):
        r = F.rank([rows[i][x] for i, x in enumerate(d)])
        projective = min(projective, r)
        if infinity not in d:
            finite = min(finite, r)
        checks += 1
    assert finite == projective == len(edges) + cover(v, edges)
    return checks


def binary_csp(rng, trials=8):
    """Full rank test for the list reduction on K_{3,3} over F4.

    Enumerate all Boolean assignments directly. In the matrix algorithm
    complete the forced edge variables, incident-pair variables and last
    diagonal, and test both the allowed lists and the full matrix rank.
    """
    F = Field(4)
    edges = list(product(range(3), range(3, 6)))
    E = range(len(edges))
    adjacent = [(i, j) for i, j in combinations(E, 2)
                if set(edges[i]) & set(edges[j])]
    columns = [{0} | {i+1 for i in E if v in edges[i]} for v in range(6)]
    columns += [{0, i+1} for i in E]
    columns += [{i+1, j+1} for i, j in adjacent]
    a, b = len(columns), 1 + len(edges)
    n = 2*a+b
    M = [[0]*n for _ in range(n)]
    for i, s in enumerate(columns):
        M[i][a+i] = M[a+i][i] = 1
        for j in s:
            M[a+i][2*a+j] = M[2*a+j][a+i] = 1

    matrix_hits = {}
    for bits in product((0, 1), repeat=6):
        X = [x if i < 3 else 2*x for i, x in enumerate(bits)]
        X += [X[i] ^ X[j] for i, j in edges]
        for i, j in adjacent:
            common, = set(edges[i]) & set(edges[j])
            X.append(X[common])
        Y = [0]*b
        for i, (x, s) in enumerate(zip(X, columns, strict=True)):
            M[i][i] = x
            for r in s:
                Y[r] ^= x
        for j, y in enumerate(Y):
            M[2*a+j][2*a+j] = y
        assert F.rank(M) == 2*a
        matrix_hits[bits] = X[6:6+len(edges)]
        # A wrong edge label cannot be rescued by the last diagonal.
        M[6][6] ^= 1
        assert F.rank(M) > 2*a
    for _ in range(trials):
        masks = [rng.randrange(1, 16) for _ in E]
        allowed = [[(x, y) for x, y in product((0, 1), repeat=2)
                    if mask & (1 << (2*x+y))] for mask in masks]
        lists = [{x ^ (2*y) for x, y in relation} for relation in allowed]
        direct = {bits for bits in matrix_hits
                  if all((bits[i], bits[j]) in allowed[e] for e, (i, j) in enumerate(edges))}
        via_list = {bits for bits, z in matrix_hits.items()
                    if all(z[e] in lists[e] for e in E)}
        assert direct == via_list
    return len(matrix_hits), trials


if __name__ == "__main__":
    for q in (2, 3, 4):
        field = Field(q)
        graphs = [(2, [(0, 1)]), (3, [(0, 1), (1, 2)])]
        if q <= 3:
            graphs.append((4, [(0, 1), (3, 2)]))
        if q == 2:
            graphs.append((3, [(0, 1), (1, 2), (2, 0)]))
        checks = sum(dag(field, *graph) for graph in graphs)
        print(f"F{q}: {checks} projective choices on {len(graphs)} graphs, including finite choices.")
    assignments, trials = binary_csp(Random(2216))
    print(f"F4 list construction: {assignments} assignments on K3,3, {trials} constraint systems.")
    print("All checks passed.")
