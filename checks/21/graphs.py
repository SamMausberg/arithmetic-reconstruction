"""Exact sparse construction for The diagonal in factor analysis, §§1–2.

The input pairs a system with one proposed rational witness. Edges and
the budget depend only on the system. The witness supplies the diagonal.
The final test reconstructs the blocks from the graph and diagonal alone.
Run with Python 3.10+. No floating point operations or external packages.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product


class System:
    def __init__(self):
        self.values, self.tests = [], []

    def var(self, x):
        assert 0 < x < 1
        self.values.append(Q(x))
        return len(self.values)-1

    def sum1(self, *xs):
        assert len(xs) in (2, 3) and sum(self.values[i] for i in xs) == 1
        self.tests.append(("sum", xs))

    def complement(self, x):
        u = self.var(1-self.values[x])
        self.sum1(x, u)
        return u

    def equal(self, x, y):
        self.sum1(x, self.complement(y))

    def half(self, x=None):
        v = self.var((self.values[x] if x is not None else Q(1))/2)
        if x is None:
            self.sum1(v, v)
        else:
            self.sum1(v, v, self.complement(x))
        return v

    def scale(self, x, k):
        for _ in range(k):
            x = self.half(x)
        return x

    def add(self, x, y):
        z = self.var(self.values[x]+self.values[y])
        self.sum1(x, y, self.complement(z))
        return z

    def gate(self, b):
        t = self.values[b]
        a, c = self.var(2*(t+t*t)), self.half()
        self.tests.append(("block", (self.complement(a), self.complement(c), b)))
        return a

    def multiply(self, x, y):
        z = self.var(self.values[x]*self.values[y])
        s, t = self.scale(x, 4), self.scale(y, 4)
        lhs = self.add(self.add(self.gate(s), self.gate(t)), self.scale(z, 6))
        self.equal(lhs, self.gate(self.add(s, t)))
        return z

    def eighths(self, *xs):
        parts = [self.scale(x, 3) for x in xs]
        z = parts[0]
        for w in parts[1:]:
            z = self.add(z, w)
        return z

    def signed_product(self, u, v):
        """u, v encode 4u-2, 4v-2."""
        r = (4*self.values[u]-2)*(4*self.values[v]-2)
        w = self.var(Q(1, 2)+r/4)
        p, h = self.multiply(u, v), self.half()
        self.equal(self.eighths(p, p, p, p, h, h, h), self.eighths(u, u, v, v, w))
        return w

    def compare(self, u, h, exponent=12):
        eta = self.scale(self.half(), exponent-1)
        slack = self.var(self.values[u]+self.values[eta]-self.values[h])
        self.equal(self.add(u, eta), self.add(h, slack))
        return slack


def compile_graph(sys):
    """Return zero-based undirected edges, a diagonal, budget and readout list."""
    diag, edges, query, target, uses = [], set(), [], set(), defaultdict(list)
    support = defaultdict(list)
    inverse = {}

    def singleton(x):
        assert x > 0
        i = len(diag)
        diag.append(1/x)
        inverse[i, i] = x
        return i

    def occurrence(j):
        i = singleton(sys.values[j])
        uses[j].append(i)
        return i

    def pair(a, b, flag):
        i = len(query)
        query.extend([list(a), list(b)])
        if flag:
            target.add((i, i+1))

    def test(*a):
        pair(a, a, True)

    for kind, xs in sys.tests:
        ids = [occurrence(j) for j in xs]
        if kind == "sum":
            test(*ids)
            continue
        ap, cp, bp = ids
        a, c, b = 1-inverse[ap, ap], 1-inverse[cp, cp], inverse[bp, bp]
        assert a*c-b*b == b
        i = len(diag)
        diag.extend([c/b, a/b])
        edges.add((i, i+1))
        inverse[i, i] = a
        inverse[i+1, i+1] = c
        inverse[i, i+1] = inverse[i+1, i] = -b
        test(i, ap)
        test(i+1, cp)
        pair((i, bp), (i+1, bp), False)
    for j, v in enumerate(sys.values):
        if not uses[j]:
            occurrence(j)
        ids = uses[j]
        if len(ids) == 1:
            test(ids[0], singleton(1-v))
        for i, k in zip(ids, ids[1:]):
            y = singleton(1-v)
            test(i, y)
            test(k, y)
        assert 1 <= len(ids)
    for j, col in enumerate(query):
        assert len(set(col)) == len(col)
        for i in col:
            support[i].append(j)

    common = defaultdict(list)
    for (a, b), x in inverse.items():
        for i in support[a]:
            for j in support[b]:
                if i < j and i//2 != j//2:
                    common[i, j].append(x)
    for (i, j), values in sorted(common.items()):
        assert len(values) == 1
        t = singleton(1-values[0])
        query[i].append(t)
        query[j].append(t)
        target.add((i, j))
    r = len(diag)
    for i, col in enumerate(query):
        edges.update((t, i+r) for t in col)
        diag.append(sum(inverse.get((a, b), 0) for a in col for b in col))
    edges.update((i+r, j+r) for i, j in target)
    return edges, diag, r, [uses[j] for j in range(len(sys.values))]


def audit(edges, diag, r):
    """No access to the equations, stored inverses or the routing."""
    n = len(diag)
    adj = [set() for _ in diag]
    for i, j in edges:
        assert 0 <= i < j < n
        adj[i].add(j)
        adj[j].add(i)
    degree = max(map(len, adj))
    assert degree <= 28
    gram = defaultdict(Q)
    blocks = 0
    for i in range(r):
        before = [j for j in adj[i] if j < r]
        assert len(before) <= 1 and diag[i] > 0
        if before and before[0] < i:
            continue
        vertices = [i]+before
        if before:
            j = before[0]
            det = diag[i]*diag[j]-1
            assert det > 0
            block = [[diag[j]/det, -1/det], [-1/det, diag[i]/det]]
            blocks += 1
        else:
            block = [[1/diag[i]]]
        viewed = sorted({v for a in vertices for v in adj[a] if v >= r})
        assert 1 <= len(viewed) <= 6
        vectors = {v: tuple(k for k, a in enumerate(vertices) if v in adj[a])
                   for v in viewed}
        assert {(k,) for k in range(len(vertices))} <= set(vectors.values())
        for v, w in combinations_with_replacement(viewed, 2):
            gram[v, w] += sum(block[k][l] for k in vectors[v] for l in vectors[w])
    expected = {(i, j): Q(1) for i, j in edges if i >= r}
    expected.update({(i, i): diag[i] for i in range(r, n)})
    assert {k: v for k, v in gram.items() if v} == expected
    return n, r, blocks, degree


def check(sys):
    g, x, r, indices = compile_graph(sys)
    bounds = audit(g, x, r)
    for i, bucket in enumerate(indices):
        assert {1/x[j] for j in bucket} == {sys.values[i]}
    return g, x, r, bounds


def main():
    last = None
    grid = [Q(i, 8) for i in range(2, 7)]
    for u, v in product(grid, repeat=2):
        sys = System()
        a, b = sys.var(u), sys.var(v)
        w = sys.signed_product(a, b)
        assert 4*sys.values[w]-2 == (4*u-2)*(4*v-2)
        g, x, r, counts = check(sys)
        assert max(x) <= 1024
        if last is not None:
            assert (g, r) == last
        last = (g, r)
    print("Signed products, 25 assignments on the same graph.")
    print("Order, budget, double blocks, maximum degree:", *counts)
    for u in (Q(1, 2)-Q(1, 8192), Q(1, 2), Q(3, 4)):
        sys = System()
        sys.compare(sys.var(u), sys.half())
        g, x, r, counts = check(sys)
        assert (max(x) <= 4096) == (u >= Q(1, 2))
        print("Comparison", str(u), "largest diagonal", str(max(x)))
    for x in (-10**10, -1, Q(0), Q(13, 17), 1, 10**10):
        x = Q(x)
        p, q = Q(1, 2)+x/(2*(1+x*x)), 1/(2*(1+x*x))
        assert (p-Q(1, 2))/q == x
        sys = System()
        t, u = sys.var(p), sys.var(q)
        # p²+q²+1/4 = p+q/2 ; scale both sides by 4
        terms = [sys.scale(z, 2) for z in (sys.multiply(t, t), sys.multiply(u, u),
                                            sys.half(sys.half()), t, sys.half(u))]
        a, b, c, d, e = terms
        sys.equal(sys.add(sys.add(a, b), c), sys.add(d, e))
        check(sys)
    print("Rational coordinate chart verified on six inputs.")
    sys = System()
    a = sys.var(Q(1, 3))
    sys.sum1(a, a, a)
    sys.var(Q(1, 6))
    check(sys)
    print("Repeated and unused variables verified.")


if __name__ == "__main__":
    main()
