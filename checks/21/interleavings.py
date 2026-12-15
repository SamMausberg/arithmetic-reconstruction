"""Exact finite-ring checks for the two interleaving constructions.

For a small arithmetic circuit, build the paired incidence data over Z/m.
The zero patterns, including designated tests, do not depend on the input.
Assemble the two inverse matrices, rescale, and undo the rescaling using
only the marked positions. Test a released equation at a second shift.
"""
from itertools import product
from math import gcd
from random import Random


def transpose(x):
    return [list(row) for row in zip(*x)]


def mul(x, y, m):
    yt = transpose(y)
    return [[sum(a*b for a, b in zip(r, c)) % m for c in yt] for r in x]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def subtract(a, b, m):
    return [[(x-y) % m for x, y in zip(r, s)] for r, s in zip(a, b)]


def assemble(a, b, c, d):
    return [x+y for x, y in zip(a+c, b+d)]


class Pairs:
    def __init__(self, m):
        self.m = m
        self.p, self.q, self.mark = [], [], []
        self.zero_p, self.zero_q, self.inc = set(), set(), []
        for i, v in enumerate(eye(3)):
            for _ in range(2):
                self.pair(v, i, set(range(3))-{i})
        self.anchor = self.pair([1, 1, 1], 2)
        self.vertical = self.line([1, 0, -1], 0, {1})
        hor = self.line([0, 1, -1], 1, {0})
        self.one = self.pair([1, 0, 1], 0, {1})
        y = self.pair([0, 1, 1], 1, {0})
        d = self.line([1, 1, -1], 0)
        self.inf = self.pair([1, -1, 0], 0, {2})
        self.origin = self.pair([0, 0, 1], 2, {0, 1})
        self.inc.extend([(self.anchor, self.vertical), (self.anchor, hor),
                         (self.one, self.vertical), (y, hor),
                         (self.one, d), (y, d), (self.inf, d)])

    def pair(self, vec, k, zero=(), dual=False):
        assert vec[k] == 1
        i = len(self.p)
        self.mark.append(k)
        assigned = [x % self.m for x in vec]
        p, q = ((eye(3)[k], assigned) if dual else (assigned, eye(3)[k]))
        self.p.append(p)
        self.q.append(q)
        for t in range(3):
            if t in (set(range(3))-{k} if dual else zero):
                self.zero_p.add((i, t))
                assert p[t] == 0
            if t in (zero if dual else set(range(3))-{k}):
                self.zero_q.add((t, i))
                assert q[t] == 0
        return i

    def line(self, vec, k, zero=()):
        return self.pair(vec, k, zero, True)

    def wire(self, t):
        x = self.pair([t, 0, 1], 2, {1})
        y = self.pair([0, t, 1], 2, {0})
        diag = self.line([1, 1, -t], 0)
        ver = self.line([1, 0, -t], 0, {1})
        hor = self.line([0, 1, -t], 1, {0})
        self.inc.extend([(x, diag), (y, diag), (self.inf, diag), (x, ver), (y, hor)])
        return x, diag, ver, hor

    def point(self, x, y, ver, hor):
        p = self.pair([x, y, 1], 2)
        self.inc.extend([(p, ver), (p, hor)])
        return p

    def circuit(self, x):
        # x, y = x², z = x²+x. First require z=1, then drop that condition.
        ax, _, vx, hx = self.wire(x)
        y = x**2
        _, _, _, hy = self.wire(y)
        z = (x+y) % self.m
        az, dz, _, _ = self.wire(z)
        add = self.point(x, y, vx, hy)
        self.inc.append((add, dz))
        u = self.point(1, x, self.vertical, hx)
        d = self.line([-x, 1, 0], 1, {2})
        self.inc.extend([(self.origin, d), (u, d), (add, d)])
        return ax, (az, self.vertical), z

    def matrices(self):
        k, m = len(self.p), self.m
        q = transpose(self.q)
        e = subtract(eye(k), mul(self.p, q, m), m)
        s = subtract(eye(3), mul(q, self.p, m), m)
        a = assemble(eye(k), self.p, [[-x % m for x in row] for row in q], s)
        b = assemble(e, [[-x % m for x in row] for row in self.p], q, eye(3))
        ia = {(i, j) for i in range(k) for j in range(k) if i != j}
        ib = {(i+k, j+k) for i in range(3) for j in range(3) if i != j}
        ia.update((i, k+j) for i, j in self.zero_p)
        ib.update((k+i, j) for i, j in self.zero_q)
        ib.update((i, i) for i in range(k))
        ib.update(self.inc)
        return a, b, ia, ib

    def normalize(self, a, b):
        m, k = self.m, len(self.p)
        h = [pow(x, -1, m) for x in a[self.anchor][k:]]
        scaling = [pow(a[i][k+t]*h[t], -1, m) for i, t in enumerate(self.mark)]
        first = [pow(a[i][i]*scaling[i], -1, m) for i in range(k)]
        last = [b[k+j][k+j]*pow(h[j], -1, m) % m for j in range(3)]
        return rescale(a, b, scaling+last, first+h, m)


def rescale(a, b, rows, cols, m):
    n = len(a)
    a1 = [[a[i][j]*rows[i]*cols[j] % m for j in range(n)] for i in range(n)]
    b1 = [[b[i][j]*pow(cols[i]*rows[j], -1, m) % m for j in range(n)] for i in range(n)]
    return a1, b1


def order_three(x, y, z, d, m):
    """A triangular multiplication test. The marked inverse entry is d⁻¹(xy-z)."""
    k = pow(d, -1, m)
    a = [[d, d*x, -d*z, 0], [0, d, 0, d*y], [0, 0, d, d], [0, 0, 0, d]]
    b = [[k, -k*x, k*z, k*(x*y-z)], [0, k, 0, -k*y], [0, 0, k, -k], [0, 0, 0, k]]
    assert mul(a, b, m) == mul(b, a, m) == eye(4)
    assert (b[0][3] % m == 0) == (x*y % m == z)


def main():
    rng = Random(181109165)
    patterns, inverse_count, scalar_count = None, 0, 0
    for m in (2, 3, 4, 5, 6, 7, 8, 9, 10, 12):
        units = [x for x in range(m) if gcd(x, m) == 1]
        for x, y, z in product(range(m), repeat=3):
            for d in units:
                order_three(x, y, z, d, m)
                scalar_count += 1
        accepted = []
        for x in range(m):
            sys = Pairs(m)
            ax, test, z = sys.circuit(x)
            a, b, ia, ib = sys.matrices()
            n, k = len(a), len(sys.p)
            if patterns is not None:
                assert patterns == (ia, ib, test)
            patterns = ia, ib, test
            assert all(a[i][j] == 0 for i, j in ia)
            assert all(b[i][j] == 0 for i, j in ib)
            assert a[ax][k] == x
            assert (b[test[0]][test[1]] == 0) == (z == 1)
            if z == 1:
                accepted.append(x)
            for _ in range(2):
                rows, cols = [rng.choices(units, k=n) for _ in range(2)]
                new_a, new_b = rescale(a, b, rows, cols, m)
                assert mul(new_a, new_b, m) == eye(n) == mul(new_b, new_a, m)
                assert sys.normalize(new_a, new_b) == (a, b)
                inverse_count += 1
        assert accepted == [x for x in range(m) if (x*x+x-1) % m == 0]
        print("Z/%d: orbits before and after erasing the test:" % m, len(accepted), m)
    print("Triangular tests:", scalar_count)
    print("Paired construction order, inverse pairs checked:", n, inverse_count)


if __name__ == "__main__":
    main()
