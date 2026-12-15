"""Exact tests for Four Smith weights and the kernel of a finite flat group homomorphism.

Pure Python 3.11+.  No floating point arithmetic or dependencies.
1. Calculate the entire kernel ideal by multiplication in the digit basis.
2. Exhaust a family of examples using the independent primitive saturation rule.
3. Test that rule on randomly chosen unrestricted semilinear matrices.
"""
from itertools import combinations_with_replacement, product
from random import Random


class Field:
    """Small prime field, or F4 in characteristic 2. F4 uses x^2=x+1."""

    def __init__(self, p):
        self.p = p
        self.q = p if p != 2 else 4
        self.mul = [[(a * b) % p for b in range(p)] for a in range(p)]
        if p == 2:
            self.mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
        self.inv = [0] + [self.mul[a].index(1) for a in range(1, self.q)]
        self.frob = [0, 1, 3, 2] if p == 2 else list(range(p))
        self.neg = list(range(4)) if p == 2 else [(-a) % p for a in range(p)]

    def add(self, a, b):
        return a ^ b if self.p == 2 else (a+b) % self.p

    def inc(self, row, key, value):
        value = self.add(row.get(key, 0), value)
        if value:
            row[key] = value
        else:
            row.pop(key, None)

    def reduce(self, basis, row):
        """Incremental elimination with increasing precision as the primary key."""
        while row:
            key = min(row)
            pivot = row[key]
            if key not in basis:
                u = self.inv[pivot]
                basis[key] = {k: self.mul[u][v] for k, v in row.items()}
                return key
            for k, v in basis[key].items():
                self.inc(row, k, self.mul[self.neg[pivot]][v])
        return None


def upper(p, tau, b, c):
    a, beta, gamma, delta = tau
    M = (p-1)*a + beta
    rho = max(0, gamma - b, c - M)
    return p*c + delta - min(gamma, beta + p*rho)


def construct(field, tau, d):
    """Returns a list F, each row (destination, valuation, leading coefficient)."""
    p = field.p
    a, beta, gamma, delta = tau
    _, b, c, D = d
    M = (p-1)*a + beta
    rho = max(0, gamma-b, c-M)
    F = [[(i, 0, 1)] for i in range(4)]
    if D <= p*c + delta-gamma:
        for i in range(3):
            F[i].append((i+1, tau[i+1]-tau[i], 1))
    else:
        F[0].extend([(1, beta-a, 1), (2, beta-a+rho, 1)])
        F[1].extend([(2, gamma-beta, 1), (2, rho, 1), (2, p*rho, field.neg[1])])
        F[2].append((3, delta-beta-p*rho, 1))
        F[3] = [(3, 0, 2)]
    for i, terms in enumerate(F):
        for j, v, _ in terms:
            assert v >= 0 and v + p*d[i] >= d[j], (tau, d, F)
    return F


def saturate(field, F, d, s):
    """Rule (3) via echelon bases of the subspace in k[pi]/pi^s."""
    p = field.p
    n = len(d)
    todo = [{n*e+i: 1} for i, e in enumerate(d) if e < s]
    basis = {}
    while todo:
        row = todo.pop()
        k = field.reduce(basis, row)
        if k is None:
            continue
        t = k // n
        todo.append({k+n: v for k, v in basis[k].items() if k+n < n*s})
        out = {}
        for pos, a in basis[k].items():
            degree, i = divmod(pos, n)
            for j, h, c in F[i]:
                v = t + p*(degree-t) + h
                if v < s:
                    field.inc(out, v*n+j, field.mul[field.frob[a]][c])
        todo.append(out)
    counts = [sum(k in basis for k in range(j*n, (j+1)*n)) for j in range(s)]
    return tuple(next((j for j, val in enumerate(counts) if val > i), s) for i in range(n))


def ideal_layers(field, F, d, s):
    """Full multiplication on all p^4 digits without using the saturation rule."""
    p = field.p
    n = len(d)
    digits = list(product(range(p), repeat=n))
    pos = dict(zip(digits, range(len(digits))))
    size = len(digits)
    basis = {}
    for i in range(n):
        for I in digits:
            J = list(I)
            J[i] += 1
            todo = [(J, d[i], 1)]
            row = {}
            while todo:
                J, e, a = todo.pop()
                if e >= s:
                    continue
                if max(J) < p:
                    field.inc(row, e*size+pos[tuple(J)], a)
                    continue
                j = J.index(p)
                J[j] -= p
                for dest, cost, scalar in F[j]:
                    K = J[:]
                    K[dest] += 1
                    todo.append((K, e+cost, field.mul[a][scalar]))
            while row:
                k = field.reduce(basis, row.copy())
                if k is None and not row:
                    break
                row = {q+size: v for q, v in row.items() if q+size < size*s}
    return tuple(size-sum(t in basis for t in range(size*j, size*(j+1))) for j in range(s))


def validate(p, tau, d):
    f = Field(p)
    F = construct(f, tau, d)
    s = tau[-1]+1
    actual = ideal_layers(f, F, d, s)
    expected = tuple(p**sum(t > j for t in tau) for j in range(s))
    assert actual == expected, (p, tau, d, actual, expected)
    assert saturate(f, F, d, s) == tau
    print("full digits", p, tau, d, actual)


def run():
    for sample in [
        (2, (3, 4, 7, 8), (3, 6, 8, 18)),
        (3, (3, 4, 10, 11), (3, 9, 11, 37)),
        (2, (2, 2, 4, 4), (2, 4, 4, 10)),
        (2, (5, 5, 9, 9), (5, 8, 11, 24)),
        (3, (2, 2, 4, 4), (2, 4, 5, 17)),
        (3, (1, 2, 4, 5), (1, 3, 7, 18)),
        (5, (1, 1, 4, 4), (1, 4, 5, 28)),
    ]:
        validate(*sample)

    for p in (2, 3, 5):
        field = Field(p)
        count = beyond = 0
        for tau in combinations_with_replacement(range(1, 6), 4):
            a, beta, gamma, delta = tau
            for b in range(beta, (p-1)*a+beta+1):
                for c in range(max(b, gamma), p*b+gamma-beta+1):
                    end = upper(p, tau, b, c)
                    base = p*c+delta-gamma
                    # Every endpoint. All distinct low-precision inputs are also tested.
                    for D in sorted({max(c, delta), base, min(base+1, end), end}):
                        d = (a, b, c, D)
                        F = construct(field, tau, d)
                        got = saturate(field, F, d, delta+1)
                        assert got == tau, (p, tau, d, F, got)
                        beyond += D > base
                        count += 1
        print("constructed endpoint checks", p, count, "beyond ordinary chain", beyond)

    rng = Random(17062026)
    for p in (2, 3):
        field = Field(p)
        count = 0
        beyond = 0
        for _ in range(4000):
            n = rng.choice([4, 5, 6])
            d = tuple(sorted(rng.randint(1, 24) for _ in range(n)))
            F = [[] for _ in d]
            for i in range(n):
                for j in range(n):
                    e = max(0, d[j]-p*d[i]) + rng.randrange(4)
                    if rng.randrange(3):
                        F[i].append((j, e, rng.randrange(1, field.q)))
                    if rng.randrange(4) == 0:
                        F[i].append((j, e+1, rng.randrange(1, field.q)))
            tau = saturate(field, F, d, d[-1]+1)
            a, beta, gamma, delta = tau[:4]
            _, b, c, D = d[:4]
            assert a == d[0]
            assert beta <= b <= (p-1)*a+beta
            assert gamma <= c <= p*b+gamma-beta
            assert delta <= D <= upper(p, tau[:4], b, c), (p, tau, d, F)
            beyond += D > p*c+delta-gamma
            count += 1
        print("unrestricted matrices of ranks 4 to 6", p, count, "beyond ordinary chain", beyond)


if __name__ == "__main__":
    run()
