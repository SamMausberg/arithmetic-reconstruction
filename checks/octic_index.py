"""Finite calculation in the proof for Q(5^(1/8)). Requires only Python 3.9+."""

from functools import lru_cache
from itertools import product
from math import lcm
import sys


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum(
        (-1) ** i * row[0] * determinant([r[1:] for r in rows[:i] + rows[i + 1 :]])
        for i, row in enumerate(rows)
    )


def resultant(G, m):
    """Norm of G_1 in (Z/m)[X]/G_0. G is monic, in increasing order."""
    f, g = zip(*G)
    assert (f[-1], g[-1]) == (1, 0) and len(f) == 5
    rows = []
    h = g[:4]
    for _ in range(4):
        rows.append(h)
        h = tuple((x - h[-1] * y) % m for x, y in zip((0,) + h[:3], f[:4]))
    return determinant(rows) % m


def orbit(seed, multiply):
    values = [seed]
    while True:
        next_value = multiply(values[-1])
        if next_value == seed:
            return values
        values.append(next_value)


def step(a, m, periods, states):
    """Extend both exponents to common periods and retain the soluble classes."""

    class R(tuple):
        # x + y*w, w^2 = w + 1.
        def __new__(cls, x, y=0):
            return tuple.__new__(cls, (x % m, y % m))

        def __add__(self, other):
            return R(self[0] + other[0], self[1] + other[1])

        def __neg__(self):
            return R(-self[0], -self[1])

        def __sub__(self, other):
            return self + (-other)

        def __mul__(self, other):
            x, y = self
            if isinstance(other, int):
                return R(x * other, y * other)
            u, v = other
            return R(x * u + y * v, x * v + y * u + y * v)

        __rmul__ = __mul__

    w, z = R(0, 1), R(-1, 2)
    W = orbit(R(1), lambda x: x * w)

    def mul_e(pair):
        u, v = pair
        return u * w * w + z * v * w, u * w + v * w * w

    E = orbit((R(1), R(0)), mul_e)
    roots = {}
    for x, y in product(range(m), repeat=2):
        r = R(x, y)
        roots.setdefault(r * r, []).append(r)

    @lru_cache(None)
    def possible(U, V, D):
        if "--direct" in sys.argv:
            from octic_direct import possible_direct

            return possible_direct(tuple(U), tuple(V), tuple(D), m)
        # E(X)=(X-H)^2+z(D^2-2UV), F(X)=2D(X-H)+U^2+zV^2.
        # Build G=E^2-z F^2 from its constant through leading coefficient.
        for j in range(m):
            H = R(0, j)
            A = H * H + z * (D * D - 2 * U * V)
            B = U * U + z * V * V - 2 * D * H
            G = (
                A * A - z * B * B,
                -4 * (A * H + z * D * B),
                2 * A + 4 * (H * H - z * D * D),
                -4 * H,
                R(1),
            )
            if resultant(G, m) == 1:
                return True
        return False

    @lru_cache(None)
    def passes(sign, h, k, t):
        u, v = E[k]
        if a == -9:
            u, v = u + sign * z * w * v, v + sign * w * u
        delta = h * R(30, 48) if a == 1 else h * w  # 6*w^6 = 30 + 48*w
        for d in roots.get(delta + u * v, ()):
            if possible(u * W[t], v * W[t], d * W[t]):
                return True
        return False

    K, T = periods
    M, N = lcm(K, len(E)), lcm(T, len(W))
    surviving = [
        (s, h, i, j)
        for s, h, k, t in states
        for i in range(k, M, K)
        for j in range(t, N, T)
        if passes(s, h, i % len(E), j % len(W))
    ]
    return (M, N), surviving


def verify(a, moduli):
    signs = [(1, h) for h in (-1, 0, 1)] if a == 1 else list(product((1, -1), repeat=2))
    states = [(s, h, 0, 0) for s, h in signs]
    periods = (1, 1)
    print("a   modulus   period k   period t   surviving classes")
    for m in moduli:
        periods, states = step(a, m, periods, states)
        print(
            f"{a:2d} {m:8d} {periods[0]:10d} {periods[1]:10d} {len(states):19d}",
            flush=True,
        )
    if states:
        raise ArithmeticError("The listed moduli do not rule out all classes.")


if __name__ == "__main__":
    verify(1, [11, 16, 19, 31, 41, 49, 71, 29, 181])
    verify(-9, [9, 11, 31, 41, 49, 71, 29, 181, 109, 541, 449])
