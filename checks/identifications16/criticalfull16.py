#!/usr/bin/env python3
"""Check the full-tournament criticality argument by exact small obstructions.

Python 3.10+, run alongside orders16.py. Budgets zero and one coincide
for inversion number and tournament minimum rank. The full order comes
from appending a vertex to a solved deletion. Its symmetric completion
may have rank as large as two above the deletion budget.
"""

from itertools import combinations, permutations
from orders16 import add, apply, basis, dot, tournament

if not __debug__:
    raise SystemExit("Assertions are required.")


def catalogue(n, budget):
    # Generate every tournament obtainable from a transitive tournament.
    edges = list(combinations(range(n), 2))
    flips = {}
    for mask in range(1 << (n*budget)):
        value = sum(1 << b for b, (i, j) in enumerate(edges) if mask >> i & mask >> j & 1)
        flips[value] = tuple(mask >> i & 1 for i in range(n))
    solutions = {}
    for p in permutations(range(n)):
        code = sum(1 << b for b, (i, j) in enumerate(edges) if p[i] < p[j])
        for value, z in flips.items():
            solutions.setdefault(code ^ value, z)
    return solutions


def delete_code(T, i):
    kept = [j for j in range(len(T)) if j != i]
    return sum(T[a][b] << h for h, (a, b) in enumerate(combinations(kept, 2)))


def factor(H):
    # Nonsingular quotient via representatives of a basis of the column space.
    W = ()
    cols = []
    coordinates = {0: 0}
    for i, x in enumerate(H):
        X = add(W, x)
        if X != W:
            coordinates.update({u ^ x: v | (1 << len(W)) for u, v in coordinates.items()})
            W = X
            cols.append(i)
    B = tuple(sum((H[i] >> j & 1) << h for h, j in enumerate(cols)) for i in cols)
    w = [coordinates[x] for x in H]
    assert len(basis(B)) == len(B) == len(basis(w))
    assert all(dot(apply(B, x), y) == (H[i] >> j & 1)
               for i, x in enumerate(w) for j, y in enumerate(w))
    return B, w


def check(T, k, deletions):
    n = len(T)
    # Solve the last deletion, append that vertex, then factor its completion.
    z = deletions[-1]
    order = sorted(range(n-1), key=lambda i: sum(T[i][j] ^ (z[i] & z[j])
                                                  for j in range(n-1) if i != j), reverse=True)
    order.append(n-1)
    H = [sum(((z[i] & z[j]) if j < n-1 else T[-1][i]) << b
             for b, j in enumerate(order)) for i in order[:-1]]
    H.append(sum(T[-1][i] << b for b, i in enumerate(order[:-1])))
    B, w = factor(H)
    d = len(B)
    assert d <= k+1
    diffs = [a ^ b for a, b in zip(w, w[1:])]
    tests = []
    for i, v in enumerate(order):
        old = [j for j in range(n) if j != i]
        labels = deletions[v]
        xs = [w[j] | (labels[order[j] - int(order[j] > v)] << d) for j in old]
        F = B + ((1 << d,) if k > 1 else ())
        P = [sum(dot(apply(F, x), y) << j for j, y in enumerate(xs)) for x in xs]
        s = len(basis(P))
        span = {0}
        for x in xs:
            span |= {x ^ y for y in span}
        A = {x % (1 << d) for x in span if all(not dot(apply(F, x), y) for y in xs)}
        a = len(basis(A))
        assert s <= d+k-1-2*a
        incident = {i-1, i} & set(range(n-1))
        covered = {j for j, x in enumerate(diffs) if x not in A}
        assert incident <= covered and len(covered) <= 2*s+2
        imgs = {0: 0}
        for j, x in zip(P, old):
            for y, b in list(imgs.items()):
                image = b ^ w[x]
                if y ^ j in imgs:
                    assert imgs[y ^ j] ^ image in A
                imgs[y ^ j] = image
        assert len(basis(list(imgs.values()) + list(A))) >= d-1
        gaps = {u: P[h] ^ P[h+1] for h, (u, v) in enumerate(zip(old, old[1:])) if u+1 == v}
        assert all(gaps[j] for j in covered-incident)
        tests.append((a, A, gaps, incident))
    tests.sort(key=lambda t: t[0])
    U = tests[0][1]
    for a, A, gaps, incident in tests[1:]:
        t = len(basis(U)) - len(basis(U & A))
        newly = [gaps[j] for j, x in enumerate(diffs) if x in U-A and j not in incident]
        assert len(newly) <= 2*len(basis(newly)) <= 2*(k-a+t)
        U &= A
    assert not any(x in U for x in diffs)
    assert n <= k*k//2 + 4*k + 3
    return d


if __name__ == "__main__":
    for k, sizes in [(1, range(3, 5)), (2, range(4, 7))]:
        for n in sizes:
            full, smaller = catalogue(n, k-1), catalogue(n-1, k-1)
            total = 0
            ranks = set()
            for code in range(1 << (n*(n-1)//2)):
                if code in full:
                    continue
                matrix = tournament(n, code)
                witnesses = [smaller.get(delete_code(matrix, j)) for j in range(n)]
                if None in witnesses:
                    continue
                ranks.add(check(matrix, k, witnesses))
                total += 1
            print(f"budget {k-1}, n={n}: {total} labeled minimal obstructions, ranks {sorted(ranks)}.")
