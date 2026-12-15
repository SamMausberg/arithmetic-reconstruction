#!/usr/bin/env python3
"""Check forbidden induced subgraphs by exhaustive diagonal minimization.

For the full census, code the adjacency rows of each labelled graph as bit
strings. One additional set of tests concerns the predicted extremizers on
12 vertices. No optimization from the paper is used in computing the minima.
"""
from itertools import combinations
from functools import lru_cache

if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def rank(rows):
    pivots = {}
    for a in rows:
        while a:
            j = a.bit_length()
            if j not in pivots:
                pivots[j] = a
                break
            a ^= pivots[j]
    return len(pivots)


def graphs(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        A = [0]*n
        for k, (i, j) in enumerate(pairs):
            if mask >> k & 1:
                A[i] |= 1 << j
                A[j] |= 1 << i
        yield tuple(A)


def delete(A, i):
    return tuple((x & ((1 << i)-1)) | ((x >> (i+1)) << i)
                 for j, x in enumerate(A) if i != j)


def finite_costs(A):
    """Minimum rank and dot product dimension, using the binary Gram criterion."""
    base = rank(A)
    changed = len(A)+1
    for diag in range(1, 1 << len(A)):
        changed = min(changed, rank(x ^ (diag & (1 << i)) for i, x in enumerate(A)))
    return min(base, changed), min(base+int(bool(base)), changed)


@lru_cache(maxsize=None)
def costs(A):
    """Add the variant allowing one unit of budget per omitted vertex."""
    d, c = finite_costs(A)
    paid = min([d] + [1 + costs(delete(A, i))[2] for i in range(len(A))])
    return d, c, paid


def triple_quotient(A):
    rows = sorted(set(A))
    assert all(A.count(row) == 3 for row in rows)
    indices = [A.index(row) for row in rows]
    quotient = tuple(sum(((row >> j) & 1) << h for h, j in enumerate(indices))
                     for row in rows)
    assert rank(quotient) == len(quotient)
    return quotient


def inspect(n):
    critical = [0]*3
    sharp = [0]*3
    exceptional = 0
    for A in graphs(n):
        full = costs(A)
        smaller = [costs(delete(A, i)) for i in range(n)]
        for j, value in enumerate(full):
            m = max(C[j] for C in smaller)
            if value <= m:
                continue
            critical[j] += 1
            bound = 3*m if j == 1 and m and m % 2 == 0 else 2*m+2
            assert n <= bound
            sharp[j] += int(n == bound)
            if j == 1 and n == 3*m and full[0] == m:
                assert len(triple_quotient(A)) == m
                exceptional += 1
    print(f"n={n}, labelled graphs {1 << (n*(n-1)//2)}, critical {critical}, "
          f"attaining the bound {sharp}, alternating triple cases {exceptional}")


def extremizers():
    count = 0
    for G in graphs(4):
        if rank(G) != 4:
            continue
        H = tuple(sum(7 << (3*j) for j in range(4) if row >> j & 1)
                  for row in G for _ in range(3))
        triple_quotient(H)
        assert finite_costs(H) == (4, 5)
        # All vertices in a given triple are interchangeable.
        for i in (0, 3, 6, 9):
            assert finite_costs(delete(H, i)) == (4, 4)
        count += 1
    print(f"All {count} nonsingular four-vertex quotients give critical graphs of order 12.")


if __name__ == "__main__":
    print("Columns use the order minimum rank, dot product dimension, paid rank.")
    for n in range(1, 7):
        inspect(n)
    extremizers()
    print("Every check passed.")
