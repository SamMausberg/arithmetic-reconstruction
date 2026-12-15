#!/usr/bin/env python3
"""Exact checks of a single deletion by the two sharp selectors.

Run beside diagonal16.py. The testing oracle enumerates subspaces to compute
the two smallest maximizers. This avoids dependence on the diagram algorithm,
whose polynomial running time is not tested here. Feasibility uses all diagonal
choices, with None representing a paid index.
"""
from itertools import combinations, product
from random import Random
from diagonal16 import basis, rank, known_rows


def rowbasis(V, p):
    return [V[i] for i in basis(V, p)]


def dot(x, y, p):
    return sum(a*b for a, b in zip(x, y)) % p


def kernel(H, n, p):
    A = [list(row) for row in H]
    pivots = []
    for j in range(n):
        k = len(pivots)
        h = next((i for i in range(k, len(A)) if A[i][j]), None)
        if h is None:
            continue
        A[h], A[k] = A[k], A[h]
        c = pow(A[k][j], -1, p)
        A[k] = [b*c % p for b in A[k]]
        for i in range(len(A)):
            if i != k and A[i][j]:
                A[i] = [(a-A[i][j]*b) % p for a, b in zip(A[i], A[k])]
        pivots.append(j)
    X = []
    for j in range(n):
        if j not in pivots:
            x = [int(h == j) for h in range(n)]
            for i, col in enumerate(pivots):
                x[col] = -A[i][j] % p
            X.append(tuple(x))
    return X


def spaces(n, p):
    """All subspaces, once each, by reduced row echelon form."""
    for d in range(n+1):
        for pivots in combinations(range(n), d):
            free = [(i, j) for i in range(d) for j in range(pivots[i]+1, n)
                    if j not in pivots]
            for entries in product(range(p), repeat=len(free)):
                A = [[int(k == j) for k in range(n)] for j in pivots]
                for (i, j), x in zip(free, entries):
                    A[i][j] = x
                yield [tuple(row) for row in A]


def lift(W, V, p):
    return [tuple(dot(c, col, p) for col in zip(*V)) for c in W]


def operators(H, x, p):
    result = []
    for j, row in enumerate(H):
        h = dot(x, row, p)
        if h or x[j]:
            a = [x[j]*v % p for v in row]
            a[j] = (a[j]-h) % p
            result.append(a)
    return result


def projected(H, D, X, p):
    """Sets of lines containing the projected subspace, per position."""
    return [[a for a in options
             if all((x[i] == 0 if a is None else
                     (dot(H[i], x, p)+a*x[i]) % p == 0) for x in X)]
            for i, options in enumerate(D)]


def optimizer(H, p, restricted=None):
    n = len(H) if restricted is None else len(restricted)
    cache = {}
    best, answer = (-1, 0), []
    for W in spaces(n, p):
        if restricted is not None:
            W = lift(W, restricted, p)
        images = []
        for x in W:
            if x not in cache:
                cache[x] = rowbasis(operators(H, x, p), p)
            images.extend(cache[x])
        score = (len(W)-rank(images, p), -len(W))
        if score > best:
            best, answer = score, W
    return answer


def rank_step(H, D, p):
    n = len(H)
    V = optimizer(H, p)
    assert all(projected(H, [list(range(p))+[None] for _ in H], V, p))
    equations = []
    for i, possible in enumerate(projected(H, D, V, p)):
        if not possible:
            equations.append([x[i] for x in V])
            equations.append([dot(x, H[i], p) for x in V])
    W = lift(kernel(equations, len(V), p), V, p)
    L = optimizer(H, p, W) if W != V else V
    assert all(projected(H, D, L, p))
    j = next((i for i in range(n) if any(x[i] for x in L or V)), 0)
    return j, L


def clique_step(H, m):
    n = len(H)
    assert n > 3*m and m > 0 and rank(H, 2) == m
    sets = (list(S) for s in range(n+1) for S in combinations(range(n), s))
    T = max(sets, key=lambda S: len(S)-3*rank([H[j] for j in S], 2))
    i = T[0]
    L = {}
    for j in [None]+list(set(range(n))-{i}):
        S = set(T)-{j}
        missing = [[int(h == l) for h in range(n)] for l in set(range(n))-S]
        V = kernel(H+missing, n, 2)
        assert {h for h in range(n) if any(x[h] for x in V)} == S
        L[j] = V
    return i, L


def equations(H, diag, p):
    A = [list(row) for row in H]
    for j, a in enumerate(diag):
        if a is None:
            A[j] = [int(i == j) for i in range(len(H))]
        else:
            A[j][j] = a
    return A


def cost(H, diag, p, gram):
    d = rank(equations(H, diag, p), p)
    return d+int(gram and d > 0 and not any(diag))


def check(H, D, p, m, gram=False):
    n = len(H)
    if gram:
        i, options = clique_step(H, m)
    else:
        assert n > 2*m+2
        i, L = rank_step(H, D, p)
    kept = [a for a in range(n) if a != i]
    h = known_rows(H, kept)
    solutions = 0
    if gram:
        assert n > 3*m
    else:
        options = {}
    for x in product(*(D[j] for j in kept)):
        if cost(h, x, p, gram) > m:
            continue
        solutions += 1
        r = cost(h, x, p, False)
        full = list(x)
        full.insert(i, None)
        protect = None
        if gram:
            if r == m:
                protect = full.index(1)
            L = options[protect]
        assert any(y[i] for y in L)
        K = kernel(equations(H, full, p), n, p)
        assert len(K) == n-1-r
        extra = [z for y in L for z in operators(H, y, p)]
        intersect = kernel(equations(H, full, p)+extra, n, p)
        W = rowbasis(L+intersect, p)
        assert len(W) > len(K)
        lines = projected(H, D, W, p)
        assert all(lines)
        target = [group[0] for group in lines]
        if protect is not None:
            assert 1 in lines[protect]
            target[protect] = 1
        assert cost(H, target, p, gram) <= m
    # In negative instances check the rejection against full enumeration.
    if not solutions:
        assert all(cost(H, x, p, gram) > m for x in product(*D))
    return solutions


def trials(p, n, m, samples):
    rng = Random(16161+n+p)
    yes = total = count = 0
    for k in range(samples):
        d = m if k % 2 == 0 else n
        left = [[rng.randrange(p) for _ in range(d)] for _ in range(n)]
        right = [[rng.randrange(p) for _ in range(d)] for _ in range(n)]
        H = [[dot(x, y, p) if i != j else 0 for j, y in enumerate(right)]
             for i, x in enumerate(left)]
        for mode in ('paid', 'finite', 'constrained'):
            if mode == 'constrained':
                D = [rng.sample(range(p), rng.randint(1, p)) for _ in H]
            else:
                D = [list(range(p))+([None] if mode == 'paid' else []) for _ in H]
            lifts = check(H, D, p, m)
            count += 1
            yes += int(lifts > 0)
            total += lifts
    print(f"F{p}, n={n}, m={m}: {count} instances, {yes} feasible, {total} lifts.")


def clique_examples():
    total = 0
    for groups in [(4, 3), (2, 5), (1, 7), (2, 3, 2),
                   (1, 2, 4, 6), (2, 2, 2, 7), (3, 3, 3, 4)]:
        labels = [i for i, a in enumerate(groups) for _ in range(a)]
        if len(groups) == 4:
            H = [[int(abs(i-j) == 1) for j in labels] for i in labels]
        else:
            H = [[int(i != j) for j in labels] for i in labels]
        m = rank(H, 2)
        total += check(H, [[0, 1]]*len(H), 2, m, gram=True)
    print(f"Seven clique-dimension tests at ranks two and four: {total} lifts.")


if __name__ == "__main__":
    trials(2, 5, 1, 40)
    trials(3, 5, 1, 9)
    trials(2, 7, 2, 3)
    clique_examples()
    print("All selected deletions and extensions passed.")
