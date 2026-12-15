"""Small exact checks for When puncturing produces a Gabidulin code (GP)
and Frobenius conjugates of a rank-metric code (FP). Python 3.10+, no imports
outside the standard library. Run with python3 check_rank_metric.py.

Finite checks only. They do not prove the asymptotic results.
"""
from itertools import combinations, product
from math import gcd
from random import Random


class BinaryField:
    """Polynomial basis. Test the chosen modulus before using it."""
    def __init__(self, modulus):
        self.modulus = modulus
        self.degree = modulus.bit_length() - 1
        self.order = 1 << self.degree
        # Every reducible polynomial has a factor of degree at most half.
        for g in range(2, 1 << (self.degree // 2 + 1)):
            f = modulus
            while f.bit_length() >= g.bit_length():
                f ^= g << (f.bit_length() - g.bit_length())
            assert f != 0

    def mul(self, x, y):
        value = 0
        while y:
            if y & 1:
                value ^= x
            y >>= 1
            x <<= 1
            if x >= self.order:
                x ^= self.modulus
        return value

    def power(self, x, n):
        y = 1
        while n:
            if n & 1:
                y = self.mul(y, x)
            x = self.mul(x, x)
            n >>= 1
        return y

    def determinant2(self, a, b, c, d):
        return self.mul(a, d) ^ self.mul(b, c)

    def rank(self, rows):
        pivots = {}
        for row in rows:
            v = list(row)
            for i in range(len(v)):
                a = v[i]
                if not a:
                    continue
                if i not in pivots:
                    inv = self.power(a, self.order - 2)
                    pivots[i] = [self.mul(x, inv) for x in v]
                    break
                v = [x ^ self.mul(a, y) for x, y in zip(v, pivots[i])]
        return len(pivots)


def xor_sum(xs):
    value = 0
    for x in xs:
        value ^= x
    return value


def span(basis):
    vectors = [0]
    for b in basis:
        vectors += [b ^ x for x in vectors]
    return vectors


def check_trace_perturbation():
    # GP, q=2, m=10, N=5, k=2 and n=4.
    field = BinaryField((1 << 10) | (1 << 3) | 1)
    L = [x for x in range(field.order) if field.power(x, 32) == x]
    assert len(L) == 32 and 2 not in L
    basis = []
    for x in L:
        if x not in span(basis):
            basis.append(x)
    assert len(basis) == 5
    inputs = span(basis)
    trace = [xor_sum(field.power(x, 1 << j) for j in range(5)) for x in inputs]
    assert set(trace) == {0, 1}
    twisted = [field.mul(x, x) ^ (t << 1) for x, t in zip(inputs, trace)]
    # All 465 independent input pairs, not only pairs from the chosen basis.
    for i, j in combinations(range(1, 32), 2):
        assert field.determinant2(inputs[i], inputs[j], twisted[i], twisted[j])

    def rank(indices, step):
        rows = [[v[i] for i in indices] for v in (inputs, twisted)]
        return field.rank(rows + [[field.power(x, 1 << step) for x in row]
                                  for row in rows])

    assert all(rank([1, 2, 4, 8, 16], s) == 4 for s in (1, 3, 7, 9))
    special = []
    for a in range(1, 32):
        h = [i for i in range(32) if (i & a).bit_count() % 2 == 0]
        # All elements of a hyperplane give the same rank as any of its bases.
        if rank(h, 1) == 3:
            special.append(h)
    assert special == [[i for i, t in enumerate(trace) if not t]]
    print("GP   465 MRD tests, no generalized step, exactly 1 of 31 hyperplanes")


def check_exponents():
    # FP, q=4, k=3, N=5. Here es = 6 ≡ 1 modulo 5.
    field = BinaryField((1 << 10) | (1 << 3) | 1)
    roots = sum(field.power(x, 4**3) == field.power(x, 2) for x in range(field.order))
    assert roots == 32
    # FP, q=3, k=3. Check the congruence and the cyclic root count.
    for u in range(1, 7):
        n = 4 * 5 ** (u - 1)
        s = next(a for a in range(1, n) if pow(3, a, 5**u) == 2)
        assert gcd(s, n) == 1
        assert gcd(3**s - 2, 3**n - 1) % (5**u) == 0
    print("FP   32 of 1024 roots for q=4 and six prime-field congruences")


def check_binary_symbolic_tests():
    # FP, q=2, k=3, n=4. For each compressed sequence find one point where
    # all Hall determinants are nonzero. This certifies each tested identity
    # is a nonzero polynomial, with no probabilistic inference.
    field = BinaryField((1 << 32) | 0x8D)
    planes = sorted({tuple(sorted((x, y, x ^ y))) for x, y in combinations(range(1, 16), 2)})
    assert len(planes) == 35
    patterns = [(a, b, c) for a, b, c in combinations(range(35), 3)
                if not set(planes[a]).intersection(planes[b], planes[c])]
    assert len(patterns) == 6020
    mul = field.mul
    det = field.determinant2

    def cross(u, v):
        return (det(u[1], u[2], v[1], v[2]), det(u[2], u[0], v[2], v[0]),
                det(u[0], u[1], v[0], v[1]))

    rng = Random(2391)
    for a, b in product(range(1, 5), repeat=2):
        inputs = span([rng.randrange(field.order) for _ in range(4)])
        points = [(x, field.power(x, 1 << a), field.power(x, 1 << (a + b))) for x in inputs]
        rows = [cross(points[i], points[j]) for i, j, _ in planes]
        pairs = {(i, j): cross(rows[i], rows[j]) for i, j in combinations(range(35), 2)}
        for i, j, k in patterns:
            y = pairs[i, j]
            z = rows[k]
            assert mul(y[0], z[0]) ^ mul(y[1], z[1]) ^ mul(y[2], z[2])
    print("FP   16 exponent lists x 6020 unordered binary Hall triples")


if __name__ == "__main__":
    check_trace_perturbation()
    check_exponents()
    check_binary_symbolic_tests()
