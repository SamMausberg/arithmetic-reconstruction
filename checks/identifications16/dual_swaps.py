"""Check the two exterior-square maps for all bipartitions at 4 <= k <= 11.

Uses only the standard library. Coordinates of the dual quotient omit p_1.
The vacant slot represents z. Matrices are lists of columns unless indicated.
"""

from itertools import combinations


def echelon(cols, prime):
    pivots = {}
    for column in cols:
        v = [x % prime for x in column]
        for j, a in enumerate(v):
            if a == 0:
                continue
            if j not in pivots:
                pivots[j] = [x * pow(a, -1, prime) % prime for x in v]
                break
            v[:] = [(x - a*y) % prime for x, y in zip(v, pivots[j])]
    return pivots


def solve(left, right, prime):
    """Return the rows of T solving left*T=right with invertible left."""
    n = len(left)
    pivots = echelon(zip(*(left+right)), prime)
    assert len(pivots) == n and max(pivots) < n
    for i in reversed(range(n)):
        for j in range(i):
            a = pivots[j][i]
            if a:
                pivots[j] = [(x-a*y) % prime for x, y in zip(pivots[j], pivots[i])]
    return [pivots[i][n:] for i in range(n)]


def unit(j, d):
    return [int(i == j) for i in range(d)]


def add(x, y, c=1):
    return [s+c*t for s, t in zip(x, y)]


def test(k, a, prime):
    b = k-a
    pairs = list(combinations(range(k), 2))
    size = len(pairs)
    # First p at index 0, first q at index a. The relation is sum p = sum q.
    z = unit(0, k)
    labels = [[0] + [-1]*(a-1) + [1]*b] + [unit(i, k) for i in range(1, k)]
    h = [add(labels[j], labels[a+j], -1) if j < a else labels[a+j] for j in range(b)]
    assert len(echelon(h[1:], prime)) == b-1

    def wedge(x, y):
        return [x[i]*y[j]-x[j]*y[i] for i, j in pairs]

    left, right = [], []
    for s, t in pairs:
        x = y = wedge(labels[s], labels[t])
        if s < a and t == a+s:
            x = add(x, wedge(labels[s], z))
            y = add(y, wedge(labels[t], z))
        if s == a and t > a:
            x = add(x, wedge(h[t-a], z))
        if s == 0 and 0 < t < a:
            y = add(y, wedge(h[t], z), -1)
        if s == 0 and t >= 2*a:
            y = add(y, wedge(labels[t], z))
        left.append(x)
        right.append(y)
    assert len(echelon(left, prime)) == len(echelon(right, prime)) == size
    differences = [add(x, y, -1) for x, y in zip(left, right)]
    assert len(echelon(differences, prime)) == b-1
    for i, image in enumerate(labels):
        target = [wedge(image, unit(j, k)) for j in range(k)]
        columns = left if i < a else right
        star = [c for pair, c in zip(pairs, columns) if i in pair]
        assert len(echelon(star+target, prime)) == k-1, (k, a, prime, i, image, star, target)
    T = solve(left, right, prime)
    for i, row in enumerate(T):
        square = [0]*size
        for c, s in zip(row, T):
            if c:
                square = add(square, s, c)
        assert [x % prime for x in square] == unit(i, size)


if __name__ == "__main__":
    for prime in (2, 3, 5, 7):
        count = 0
        for k in range(4, 12):
            for a in range(1, k//2+1):
                test(k, a, prime)
                count += 1
        print("Field size", prime, "partitions", count,
              "invertibility, rank, all stars and involution passed")
