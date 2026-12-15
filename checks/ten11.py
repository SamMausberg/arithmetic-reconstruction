"""Evaluate the rank coordinates of the ten labelled spaces over F_2."""

from itertools import chain
from functools import lru_cache


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def check(mu, damaged=False):
    d = 3 * (2**mu - 1)
    step = (d + 1) // 2
    P = {j % d for j in range(3, 3 * 2 ** (mu - 1) + 1)}
    S = {3 * 2**j % d for j in range(mu)}

    # Labels 0..3 axes, 4..8 graphs, 9 the split space.
    def unit(i, j):
        return 1 << (d * i + (j % d))

    spaces = [[unit(i, j) for j in range(d)] for i in range(4)] + [[] for _ in range(5)]
    for j in range(d):
        y = ((j + 1) * step) % d
        if damaged and y < 2:
            y = 1 - y
        for a, b, c, e, g in [
            (j, j, j, j, 4),
            (j, 2 * j, j, 2 * j, 5),
            (j, j + step, j + step, 2 * j, 6),
            (j, j + 1, j + step, 2 * (j + step), 7),
            (j, j + 1, y, j, 8),
        ]:
            spaces[g].append(unit(0, a) | unit(1, b) | unit(2, c) | unit(3, e))
    spaces.append([unit(i, j) for i, D in enumerate([P, P, S, S]) for j in D])

    @lru_cache(None)
    def r(*labels):
        return rank(chain.from_iterable(spaces[i] for i in labels))

    def omit(*axes):
        return [k for k in range(4) if k not in axes]

    def extra(ij, g, h):
        i, j = divmod(ij, 10)
        A = omit(i, j)
        return r(*A, 4 + g, 4 + h) - r(*A, 4 + g)

    assert r(*range(10)) == r(0, 1, 2, 3) == 4 * d
    for g in range(4, 9):
        assert r(g) == d
        assert all(r(*omit(i), g) == 4 * d for i in range(4))
    p = [r(*omit(i), 9) - 3 * d for i in range(4)]
    assert sum(p) == r(9) and p == [len(P), len(P), mu, mu]
    table = [
        (2, 1, 0),
        (13, 1, 0),
        (12, 2, 0),
        (3, 2, 1),
        (2, 3, 2),
        (23, 3, 1),
        (13, 3, 2),
        (1, 4, 3),
        (12, 4, 1),
        (3, 4, 0),
        (23, 4, 2),
    ]
    deltas = [extra(*test) for test in table]
    assert [i for i, v in enumerate(deltas) if v] == ([8, 10] if damaged else [])
    assert [
        extra(i, g, 5) for i, g in [(1, 0), (23, 0), (2, 0), (23, 1), (1, 2), (1, 3)]
    ] == [len(P), mu, len(P), mu, 2 * len(P), len(P) + 1]
    if mu <= 4:
        all_ranks = [r(*(i for i in range(10) if (b >> i) & 1)) for b in range(1024)]
        for b in range(1024):
            for i in range(10):
                for j in range(i):
                    a, c = b | (1 << i), b | (1 << j)
                    assert (
                        all_ranks[a] + all_ranks[c] >= all_ranks[b] + all_ranks[a | c]
                    )
    print("D", d, "p", len(P), "s", mu, "v", 1, "graph discrepancies", sum(deltas))


if __name__ == "__main__":
    for m in range(1, 8):
        check(m)
    check(3, damaged=True)
