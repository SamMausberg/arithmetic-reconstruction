"""Independent determinant check for the three factors in the pure octic index."""

from itertools import product
from random import Random
from octic_index import resultant


# Write x+yw in the basis 1,w.
class Pair(tuple):
    def __new__(cls, x=0, y=0):
        return tuple.__new__(cls, (x, y))

    def __add__(self, other):
        return Pair(self[0] + other[0], self[1] + other[1])

    def __sub__(self, other):
        return Pair(self[0] - other[0], self[1] - other[1])

    def __mul__(self, other):
        x, y = self
        if isinstance(other, int):
            return Pair(x * other, y * other)
        u, v = other
        return Pair(x * u + y * v, (x + y) * (u + v) - x * u)

    __rmul__ = __mul__

    def norm(self):
        return self[0] ** 2 + self[0] * self[1] - self[1] ** 2


def det(A):
    """Bareiss elimination in integers."""
    A = [list(row) for row in A]
    sign, divisor = 1, 1
    for i in range(len(A) - 1):
        if not A[i][i]:
            pivot = next((j for j in range(i + 1, len(A)) if A[j][i]), None)
            if pivot is None:
                return 0
            A[i], A[pivot] = A[pivot], A[i]
            sign *= -1
        for j in range(i + 1, len(A)):
            for k in range(i + 1, len(A)):
                q = A[j][k] * A[i][i] - A[j][i] * A[i][k]
                assert q % divisor == 0
                A[j][k] = q // divisor
        divisor = A[i][i]
    return sign * A[-1][-1]


z = Pair(-1, 2)


def detindex(theta):
    """Direct determinant in the integral basis 1,w,a,wa,...,a^3,wa^3."""
    mat = []
    row = [Pair(1), Pair(), Pair(), Pair()]
    for _ in range(8):
        mat.append([c for x in row for c in x])
        row = [
            sum(
                (row[i] * theta[(j - i) % 4] * (z if j < i else 1) for i in range(4)),
                Pair(),
            )
            for j in range(4)
        ]
    return det(mat)


def polysquare(a):
    return [
        sum(
            (a[i] * a[j] for i, j in product(range(len(a)), repeat=2) if i + j == k),
            Pair(),
        )
        for k in range(5)
    ]


def three(theta):
    H, U, D, V = theta
    P = U * U - z * V * V
    h = D * D - U * V
    B = P * P + 4 * z * h * h
    E = [H * H + z * (D * D - 2 * U * V), -2 * H, Pair(1)]
    J = [U * U + z * V * V - 2 * D * H, 2 * D]
    G = [x - z * y for x, y in zip(polysquare(E), polysquare(J))]
    f, g = zip(*G)
    A = []
    for seq, n in ((f, 3), (g[:4], 4)):
        for i in range(n):
            A.append([0] * i + list(reversed(seq)) + [0] * (n - i - 1))
    c = det(A)
    for m in (9, 16, 49, 181, 449, 541):
        assert resultant(G, m) == c % m
    return P.norm(), B.norm(), c


def main():
    rng = Random(11)
    assert detindex([Pair(), Pair(1), Pair(), Pair()]) == 16
    for _ in range(1000):
        theta = [Pair(rng.randrange(-5, 6), rng.randrange(-5, 6)) for _ in range(4)]
        a, b, c = three(theta)
        assert detindex(theta) == a * b * c
        if a % 5:
            assert a % 5 == b % 5 == c % 5 == 1
        else:
            assert b % 5 == c % 5 == 0
        if a % 2:
            assert b % 4 == 1
        else:
            assert b % 16 == 0
        assert c % 4 == 1 or c % 16 == 0
    print("1000 full octic determinants matched the signed index factors.")
    print("6000 modular resultant values matched integer Sylvester determinants.")


if __name__ == "__main__":
    main()
