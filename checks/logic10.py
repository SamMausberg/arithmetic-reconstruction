"""Finite checks for comparison embeddings and the three-part matching tests."""

from itertools import permutations, product
from math import comb


def embedding():
    points = list(product(range(5), repeat=2))

    def cubic(v):
        a, b = v
        return tuple(a ** (3 - i) * b ** i % 5 for i in range(4))

    def cross(u, v):
        # Coefficient of s in the product of vectors in different copies of H.
        return 3 * sum((-1)**i * comb(3, i) * u[i] * v[3-i]
                       for i in range(4)) % 5

    images = {x: cubic(x) for x in points}
    assert len(set(images.values())) == 25
    determinants = {}
    for x, y in product(points, repeat=2):
        u, v = images[x], images[y]
        d = (x[0] * y[1] - x[1] * y[0]) % 5
        image_d = (cross(u, v) - cross(v, u)) % 5
        assert image_d == d**3 % 5
        determinants[x, y] = d, image_d
    for x, y, z in product(points, repeat=3):
        a, b = determinants[x, y]
        c, d = determinants[x, z]
        assert (a == c) == (b == d)
    double = tuple(2 * t % 5 for t in images[1, 0])
    assert double == images[3, 0] and double != images[2, 0]
    print("Cubic embedding over F5 verified on 15625 comparisons and both sums")


def subsets(bits):
    sub = bits
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & bits


def parity_count(rows, available):
    """Row reduction with the constant coefficient in the low bit."""
    pivots = {}
    for row in rows:
        v = ((row & available) << 1) | 1
        while v > 1 and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v == 1:
            return 0
        if v:
            pivots[v.bit_length()] = v
    return 1 << (available.bit_count() - len(pivots))


def investigate(n, bipartite):
    axes = range(n)
    triples = ([(i, i, j) for i, j in product(axes, repeat=2)] if bipartite
               else list(product(axes, repeat=3)))
    bits = {t: 1 << i for i, t in enumerate(triples)}
    rows = [sum(b for t, b in bits.items() if t[a] == i)
            for a in range(3) for i in axes]
    matchings = []
    for p, q in product(permutations(axes), repeat=2):
        if bipartite and p != tuple(axes):
            continue
        matchings.append(sum(bits[i, p[i], q[i]] for i in axes))

    # Test the actual prefix gates on every selection, for every marked set.
    cases = range(1 << len(bits))
    masks = range(1 << n)
    passing = []
    for selection in cases:
        counts = [(selection & row).bit_count() for row in rows]
        parity = all(d % 2 for d in counts)
        rejected = 0
        for i in axes:
            s = 0
            for b in bits.values():
                x = int(bool(selection & b & rows[i]))
                if s * x:
                    rejected |= 1 << i
                s ^= x
        good = [m for m in masks if parity and not (m & rejected)]
        assert good == [m for m in masks if parity and all(
            counts[i] == 1 for i in axes if m & (1 << i))]
        passing.append(good)

    # A cut is represented by the bit set of all potential crossing edges.
    if bipartite:
        cuts = {sum(b for (i, _, j), b in bits.items()
                    if ((v >> i) ^ (v >> (n+j))) & 1)
                for v in range(1 << (2*n)) if v.bit_count() % 2}
    feasible = [0, 0]
    for available in cases:
        counts = [0] * len(masks)
        for selection in subsets(available):
            for marked in passing[selection]:
                counts[marked] += 1
        assert counts[0] == parity_count(rows, available)
        assert counts[-1] == sum((available & m) == m for m in matchings)
        if bipartite:
            assert bool(counts[0]) == all(c & available for c in cuts)
            if counts[-1]:
                assert all(counts)
            if not all(c & available for c in cuts):
                assert not any(counts)
        feasible[0] += bool(counts[0])
        feasible[1] += bool(counts[-1])
    kind = "bipartite" if bipartite else "three-part"
    print(f"{kind} n={n}, {len(cases)} instances, {len(masks)} marking sets, "
          f"{feasible[0]} parity-feasible, {feasible[1]} with a perfect matching")


if __name__ == "__main__":
    embedding()
    investigate(2, False)
    for n in range(1, 4):
        investigate(n, True)
