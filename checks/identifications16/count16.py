#!/usr/bin/env python3
"""Rank distributions, feasible subspace counts and frozen optimal choices.

Run beside diagonal16.py and sharpselect16.py. The reference is a Schur
completion with unrestricted diagonal. Two independent oracles enumerate
the allowed line choices and all reduced-row-echelon subspaces respectively.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random
from diagonal16 import known_rows, rank, reference
from sharpselect16 import dot, equations, kernel, lift, optimizer, projected, spaces

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

BOTH = "both"


@lru_cache(maxsize=None)
def gaussian(n, k, p):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, p) + p**k * gaussian(n-1, k, p)


def scan(H, allowed, p, m, weighted=False):
    """Coefficients through rank m, including double equations if weighted."""
    n = len(H)
    _, P = reference(H, [tuple(range(p))]*n, m, p)
    result = [0]*(m+1)
    if P is None:
        return result
    d = rank(P, p)
    assert d <= 3*m
    Q = list(zip(*P))

    def visit(i, kept, same, skip, changed, weight):
        if not weight or changed > d+m:
            return
        assert len(same) <= 2*d
        if i == n:
            indices = sorted(kept)
            active = []
            for j in indices:
                option = kept[j]
                unit = [int(k == j) for k in indices]
                if option is None:
                    active.append(unit)
                elif option == BOTH:
                    active.extend([unit, [P[j][k] for k in indices]])
                else:
                    active.append([H[j][k] if j != k else option for k in indices])
            r = rank(active, p)
            if r > m:
                return
            terms = [0]*(m+1)
            terms[r] = weight
            for j in skip:
                e = int(P[j][j] in allowed[j])
                c = 1 if weighted else len(allowed[j])
                terms = [e*u+(c-e)*v for u, v in zip(terms, [0]+terms)]
            for h, value in enumerate(terms):
                result[h] += value
            return

        def independent(A):
            rows = [A[j] for j in same]
            return rank(rows+[A[i]], p) > rank(rows, p)

        if independent(P) or independent(Q):
            for a in list(allowed[i])+([BOTH] if weighted else []):
                w = 1-len(allowed[i]) if a == BOTH else 1
                increase = (a == P[i][i])
                visit(i+1, {**kept, i: a}, same+([i] if increase else []),
                      skip, changed+int(not increase), weight*w)
        else:
            visit(i+1, kept, same, skip+[i], changed, weight)

    visit(0, {}, [], [], 0, 1)
    return result


def subspaces(H, allowed, p, m):
    n = len(H)
    terms = scan(H, allowed, p, m, True)
    return [sum(terms[r] * gaussian(n-r, t-r, p) for r in range(t+1))
            for t in range(m+1)]


def brute_choices(H, allowed, p):
    costs = Counter()
    best, witnesses = len(H)+1, {}
    for x in product(*allowed):
        A = equations(H, x, p)
        d = rank(A, p)
        costs[d] += 1
        if d < best:
            best, witnesses = d, {}
        if d == best:
            witnesses[x] = tuple(kernel(A, len(H), p))
    return costs, best, witnesses


def test_counts(H, allowed, p, budgets):
    n = len(H)
    costs, best, optimal = brute_choices(H, allowed, p)
    feasible = Counter()
    for X in spaces(n, p):
        if all(projected(H, allowed, X, p)):
            feasible[n-len(X)] += 1
    assert len(set(optimal.values())) == feasible[best]
    for m in budgets:
        assert scan(H, allowed, p, m) == [costs[r] for r in range(m+1)]
        assert subspaces(H, allowed, p, m) == [feasible[r] for r in range(m+1)]


def test_freeze(H, allowed, p):
    n = len(H)
    _, best, optimal = brute_choices(H, allowed, p)
    V = optimizer(H, p)
    equations_zero = []
    for i, opts in enumerate(projected(H, allowed, V, p)):
        if not opts:
            equations_zero.append([v[i] for v in V])
            equations_zero.append([dot(H[i], v, p) for v in V])
    W = lift(kernel(equations_zero, len(V), p), V, p)
    L = optimizer(H, p, W) if W != V else V
    if not L:
        assert n <= 2*best
        return 0
    fixed = projected(H, allowed, L, p)
    assert all(fixed)
    for i in range(n):
        if not any(v[i] for v in L):
            continue
        assert len(fixed[i]) == 1
        S = [j for j in range(n) if j != i]
        _, b, witnesses = brute_choices(known_rows(H, S), [fixed[j] for j in S], p)
        assert b == best
        projected_optima = {}
        for x, B in optimal.items():
            assert all(a in opts for a, opts in zip(x, fixed))
            y = tuple(x[j] for j in S)
            assert y in witnesses
            K = [tuple(row[:i]+(0,)+row[i:]) for row in witnesses[y]]
            assert len(B) == len(K)+1
            assert rank(list(B)+K+L, p) == len(B) == rank(K+L, p)
            projected_optima[y] = tuple(K)
        assert len(projected_optima) == len(optimal) == len(witnesses)
        assert len(set(projected_optima.values())) == len(set(optimal.values()))
    return len(optimal)


def run(p, n, full, samples=0):
    rng = Random(1166+n+p)
    stream = product(range(p), repeat=n*(n-1)) if full else range(samples)
    count = frozen = bijections = 0
    for t, word in enumerate(stream):
        if full:
            it = iter(word)
            H = [[next(it) if i != j else 0 for j in range(n)] for i in range(n)]
        else:
            d = 1+t % n
            rows = [[rng.randrange(p) for _ in range(d)] for _ in range(n)]
            cols = [[rng.randrange(p) for _ in range(d)] for _ in range(n)]
            H = [[dot(x, y, p) if i != j else 0 for j, y in enumerate(cols)]
                 for i, x in enumerate(rows)]
        options = list(range(p))+[None]
        for allowed in ([options]*n, [list(range(p))]*n,
                        [rng.sample(options, rng.randint(1, p+1)) for _ in H]):
            test_counts(H, allowed, p, range(n+1) if n <= 3 else [0, 1, n])
            num = test_freeze(H, allowed, p)
            count += 1
            frozen += int(num > 0)
            bijections += num
    print(f"F{p}, n={n}: {count} distributions, {frozen} with strict gain, "
          f"{bijections} optimal choices in those instances.")


def large():
    for p in (2, 3):
        n, m = 40, 3
        H = [[0]*n for _ in range(n)]
        allowed = [list(range(p))+[None] for _ in H]
        # Each changed choice at i imposes x_i=0, with p choices of line.
        from math import comb
        assert scan(H, allowed, p, m) == [comb(n, r)*p**r for r in range(m+1)]
        # The horizontal choices allow every subspace.
        assert subspaces(H, allowed, p, m) == [gaussian(n, r, p) for r in range(m+1)]
        print(f"F{p}, zero matrix of order {n}, coefficients through rank {m} passed.")


if __name__ == "__main__":
    for p in (2, 3):
        for n in range(1, 4):
            run(p, n, True)
        run(p, 4, False, 15)
        run(p, 5, False, 5)
    large()
    print("All rank counts, feasible-space counts and optimum bijections passed.")
