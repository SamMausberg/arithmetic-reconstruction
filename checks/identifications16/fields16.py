#!/usr/bin/env python3
"""Exact checks of the field-independent circuit verifier and the copy guard.

Run with Python 3.10 or newer. No dependencies. Integers 0,1,2,3 encode
0,1,a,1+a in F4 with a^2 = a+1. Other fields here have prime order.
Exhaustive parts count *all* field fillings, not just binary fillings.
"""

from itertools import product
from random import Random


class Field:
    def __init__(self, q):
        self.q = q
        self.el = range(q)
        self.add = [[x ^ y if q == 4 else (x + y) % q for y in self.el]
                    for x in self.el]
        self.mul = ([[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
                    if q == 4 else [[x*y % q for y in self.el] for x in self.el])
        self.neg = [self.add[x].index(0) for x in self.el]
        self.inv = [0] + [self.mul[x].index(1) for x in self.el if x]

    def rank(self, rows):
        pivots = {}
        for row in rows:
            a = row[:]
            for j, x in enumerate(a):
                if x == 0:
                    continue
                if j not in pivots:
                    pivots[j] = [self.mul[self.inv[x]][y] for y in a]
                    break
                b = pivots[j]
                c = self.mul[self.neg[x]]
                for k in range(j, len(a)):
                    a[k] = self.add[a[k]][c[b[k]]]
        return len(pivots)

    def dot(self, a, b):
        s = 0
        for x, y in zip(a, b, strict=True):
            s = self.add[s][self.mul[x][y]]
        return s

    def column(self, d, *entries):
        col = [0] * d
        for i, x in entries:
            col[i] = self.add[col[i]][x]
        return col


def private_gate(F, gate):
    """Exhaust one private input and output (identity, NOT, or self-AND)."""
    wires = 1 if gate == "id" else 2
    s, v, t = range(2*wires, 2*wires+3)
    d = t+1
    neg, one, minus = F.neg, 1, F.neg[1]
    X, Y = list(range(wires)), list(range(wires, 2*wires))
    hits = []
    attempts = 0
    for holes in product(F.el, repeat=3*wires + 1 + (gate == "and")):
        attempts += 1
        x, y, u = (holes[j*wires:(j+1)*wires] for j in range(3))
        R = [list(x) + [0]*wires + [0, 1, 1],
             [1]*wires + list(y) + [1, 1, 0]]
        columns = [F.column(d, (X[i], one), (Y[i], one), (s, minus), (v, neg[u[i]]))
                   for i in range(wires)]
        z_input = holes[3*wires]
        columns.append(F.column(d, (X[0], z_input), (X[0], minus),
                                (Y[0], minus), (s, one)))
        if gate == "not":
            columns.append(F.column(d, (X[0], one), (X[1], one),
                                    (s, F.add[minus][minus]), (t, minus)))
        if gate == "and":
            columns.append(F.column(d, (X[0], holes[-1]), (X[1], minus),
                                    (Y[0], minus), (s, one)))
        columns.append(F.column(d, (X[-1], one), (v, minus)))
        if all(F.dot(r, col) == 0 for col in columns for r in R):
            hits.append(holes)
    expected = {"id": (1,), "not": (0, 1), "and": (1, 1)}[gate]
    z = (1, 1) if gate == "and" else (expected[0],)
    assert hits == [expected*3 + z], (F.q, gate, hits)
    return attempts


def public_and(F):
    """Check all field values for public pins and two-input AND columns."""
    minus = F.neg[1]
    attempts = 0
    for b in (0, 1):
        for x in F.el:
            # Coordinates X_i,s,t_i
            c = [1, minus, F.neg[b]]
            assert (F.dot([x, 0, 1], c) == F.dot([1, 1, 0], c) == 0) == (x == b)
            attempts += 1
    for x, y, h, z in product(F.el, repeat=4):
        # Coordinates X_i,X_h,Y_j,s
        c = [z, minus, minus, 1]
        assert (F.dot([x, h, 0, 0], c) == F.dot([1, 1, y, 1], c) == 0
                ) == (z == y and h == F.mul[x][y])
        attempts += 1
    return attempts


def small_guard(F):
    """K(x)=[x-1], a=1. Exhaust the other six copied diagonal entries."""
    attempts = 0
    inds = [0] + [1, 2]*3
    for x in F.el:
        N = [[x, 1, 0], [1, 0, 1], [0, 1, F.neg[1]]]
        target = 2 + (x != 1)
        assert F.rank(N) == target
        A = [[N[i][j] for j in inds] for i in inds]
        answer = tuple(A[i][i] for i in range(1, 7))
        hits = []
        for d in product(F.el, repeat=6):
            for i, z in enumerate(d, 1):
                A[i][i] = z
            r = F.rank(A)
            assert r >= target
            if r == target:
                hits.append(d)
            attempts += 1
        assert hits == [answer]
    return attempts


def schur(F, rng, trials=40):
    """Sample rectangular and symmetric Schur complements, including signs."""
    for it in range(trials):
        sym = it % 2 == 0
        a, n = rng.randrange(1, 5), rng.randrange(1, 5)
        m = n if sym else rng.randrange(1, 5)
        X = [rng.choice(F.el) for _ in range(a)]
        rand = lambda n, m: [[rng.choice(F.el) for _ in range(m)] for _ in range(n)]
        U = rand(n, a)
        V = U if sym else rand(m, a)
        B = rand(n, m)
        if sym:
            B = [[B[min(i, j)][max(i, j)] for j in range(m)] for i in range(n)]
        K = [[F.add[B[i][j]][F.dot([F.mul[x][u] for x, u in zip(X, U[i])], V[j])]
              for j in range(m)] for i in range(n)]
        I = [[int(i == j) for j in range(a)] for i in range(a)]
        N = [[X[i]*y for y in I[i]] + I[i] + [0]*m for i in range(a)]
        N += [I[i] + [0]*a + [r[i] for r in V] for i in range(a)]
        N += [[0]*a + U[i] + B[i] for i in range(n)]
        assert F.rank(N) == 2*a + F.rank(K)
        if sym:
            # Subtract all incident edge values to recover each vertex coefficient.
            weights = []
            for i, row in enumerate(K):
                diag = row[i]
                for j, val in enumerate(row):
                    if i != j:
                        diag = F.add[diag][F.neg[val]]
                    if i < j:
                        weights.append(({i, j}, val))
                weights.append(({i}, diag))
            recovered = [[0]*n for _ in range(n)]
            for support, x in weights:
                for i in support:
                    for j in support:
                        recovered[i][j] = F.add[recovered[i][j]][x]
            assert recovered == K
    return trials


if __name__ == "__main__":
    rng = Random(301216)
    for q in (2, 3, 4, 5, 7):
        field = Field(q)
        gates = ("id", "not", "and") if q <= 4 else ("id",)
        private = sum(private_gate(field, g) for g in gates)
        local = public_and(field)
        guard = small_guard(field) if q <= 4 else 0
        sampled = schur(field, rng)
        print(f"F{q}: private fillings {private}, public/AND assignments {local}, "
              f"copied guard diagonals {guard}, Schur samples {sampled}.")
    print("All checks passed.")
