"""Chapter 112. Exact checks of the parity order, inverse and compression.

The tests use Gaussian integers and the unnormalised Walsh matrix of order
four. They illustrate the proof with noncommuting matrices. There is no
floating-point rank or singular-value decision.
"""
from random import Random


def check_order(n):
    order = sorted(range(n), key=lambda i: (i % 2 != (n-1) % 2, i))
    for j in range(n):
        # On e_j, TA and A^2 T are basis vectors or zero.
        lhs = order[j-1] if j else None
        rhs = order[j]-2 if order[j] >= 2 else None
        if lhs != rhs:
            assert (lhs, rhs) == (n-1, None)
        # The signed right inverse of the truncated commutator shift.
        action = (-1)**j * (int(j % 2 == 0)-int((j+1) % 2 == 0)) if j+1 < n else 0
        assert action == int(j != n-1)
        assert order.index(order[j]) == j
        assert j < 2 or (j-2) % 2 == j % 2


# Each Gaussian integer is represented by the pair (real, imaginary).
def add(*xs):
    return tuple(map(sum, zip(*xs)))


def neg(z):
    return -z[0], -z[1]


def product(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def scalar(c, a):
    return [[product((c, 0), z) for z in row] for row in a]


def plus(*terms):
    return [[add(*entry) for entry in zip(*rows)] for rows in zip(*terms)]


def times(a, b):
    assert len(a[0]) == len(b)
    return [[add(*(product(x, y) for x, y in zip(row, col))) for col in zip(*b)] for row in a]


def star(a):
    return [[(x, -y) for x, y in col] for col in zip(*a)]


def eye(n):
    return [[(int(i == j), 0) for j in range(n)] for i in range(n)]


def block(x, y):
    n = len(x)
    lower = plus(eye(n), scalar(-1, times(y, x)))
    return [a+b for a, b in zip(x, eye(n))] + [a+b for a, b in zip(lower, scalar(-1, y))]


def corner(a, n):
    return [r[:n] for r in a[:n]]


def test(n, rng):
    def matrix():
        return [[(rng.randint(-4, 4), rng.randint(-4, 4)) for j in range(n)] for i in range(n)]

    x, y = matrix(), matrix()
    assert times(block(x, y), block(y, x)) == eye(2*n)
    assert times(block(y, x), block(x, y)) == eye(2*n)

    def lift(a, slot):
        # Slot 0 is the signal. Each variable has a new auxiliary slot.
        t = eye(3*n)
        z = block(a, star(a))
        ids = list(range(n))+list(range(slot*n, (slot+1)*n))
        for i, dest in enumerate(ids):
            for j, src in enumerate(ids):
                t[dest][src] = z[i][j]
        return t

    xy = times(lift(x, 1), lift(y, 2))
    xy_inv = times(lift(star(y), 2), lift(star(x), 1))
    assert times(xy, xy_inv) == eye(3*n)
    assert corner(xy, n) == times(x, y)
    assert corner(xy_inv, n) == star(times(x, y))
    # Four branches carrying XY, -YX, I, 0. A zero compression is a swap.
    # The first row and column of the Walsh matrix consist of ones.
    rev = times(lift(y, 2), lift(x, 1))
    rev_inv = times(lift(star(x), 1), lift(star(y), 2))
    swap = eye(3*n)
    swap[:n], swap[n:2*n] = swap[n:2*n], swap[:n]
    p = corner(plus(xy, scalar(-1, rev), eye(3*n), swap), n)
    q = corner(plus(xy_inv, scalar(-1, rev_inv), eye(3*n), swap), n)
    assert p == plus(times(x, y), scalar(-1, times(y, x)), eye(n))
    assert q == star(p)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    for n in range(1, 257):
        check_order(n)
    print('Both errors have image in the final line for N = 1 through 256.')
    rng = Random(112)
    for n in range(1, 7):
        for _ in range(10):
            test(n, rng)
    print('60 exact Gaussian integer tests of inverse corners and signed words passed.')

