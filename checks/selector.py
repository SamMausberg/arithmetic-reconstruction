"""Check the tripartite selector by exact cover enumeration."""

from functools import lru_cache
from itertools import product, permutations
from random import Random


def count_covers(N, triples):
    """All vertices are integers in [0,N). Each triple is a bit mask."""
    incident = [[] for _ in range(N)]
    for triple in triples:
        mask = sum(1 << v for v in triple)
        assert mask.bit_count() == 3
        for v in triple:
            incident[v].append(mask)

    @lru_cache(None)
    def solve(left):
        if left == 0:
            return 1
        best = None
        for v, row in enumerate(incident):
            if left & (1 << v):
                viable = [r for r in row if left & r == r]
                if not viable:
                    return 0
                if best is None or len(viable) < len(best):
                    best = viable
        return sum(solve(left ^ r) for r in best)

    return solve((1 << N) - 1)


def assembled(m, t, blocks):
    part = []
    edges = []

    def new(i):
        part.append(i % 3)
        return len(part) - 1

    def add(x, y, z):
        assert {part[x], part[y], part[z]} == {0, 1, 2}
        edges.append((x, y, z))

    real = {}
    for side in range(3):
        dummies = {}
        for a in range(t):
            b = [new(side + 1) for _ in range(m)]
            c = [new(side + 2) for _ in range(m)]
            for i in range(m):
                real[side, a, i] = new(side)
                dummies[a, i] = new(side)
                add(b[i], c[i], real[side, a, i])
                add(b[i], c[(i + 1) % m], dummies[a, i])
        for i in range(m):
            for j in range(t - 1):
                x, y = new(side + 1), new(side + 2)
                for a in (j, j + 1):
                    add(x, y, dummies[a, i])
    assert all(part.count(i) == (6 * t - 2) * m for i in range(3))
    for (a, b, c), block in blocks.items():
        for i, j, k in block:
            add(real[0, a, i], real[1, b, j], real[2, c, k])
    return count_covers(len(part), edges)


def test(m, t, masks):
    num = 0
    triples = list(product(range(m), repeat=3))
    indices = list(product(range(t), repeat=3))
    pairs = list(product(permutations(range(m)), repeat=2))
    for mask in masks:
        blocks = {
            a: {e for j, e in enumerate(triples) if mask >> (m**3 * k + j) & 1}
            for k, a in enumerate(indices)
        }
        direct = sum(
            all((i, f[i], g[i]) in block for i in range(m))
            for block in blocks.values()
            for f, g in pairs
        )
        assert assembled(m, t, blocks) == direct
        num += 1
    print(f"m={m}, t={t}: {num} exact matching counts agree")


if __name__ == "__main__":
    rng = Random(310703)
    test(1, 2, range(256))
    test(2, 1, range(256))
    for m, t, n in [(2, 2, 50), (3, 2, 10), (1, 3, 10)]:
        bits = (m * t) ** 3
        test(m, t, [0, 2**bits - 1] + [rng.getrandbits(bits) for _ in range(n)])
