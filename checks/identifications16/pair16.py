#!/usr/bin/env python3
"""Check pair permutations and diagonal completions over F_2.

Run with Python 3.10 or later and assertions enabled. Uses only the
standard library. A square matrix is a tuple of integer column masks.
Permutation p sends the j-th basis vector to basis vector p[j].
"""

from itertools import permutations, combinations
from random import Random
from math import factorial

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def rank(columns):
    """Binary elimination, storing a pivot at the highest occupied bit."""
    pivots = {}
    for x in columns:
        while x:
            j = x.bit_length()
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def expand(mask, n):
    """U sends bit i to both bits of pair i."""
    return sum(3 << (2*i) for i in range(n) if mask >> i & 1)


def matrix(code, n):
    return tuple((code >> (n*j)) & ((1 << n)-1) for j in range(n))


def diagonal_costs(A):
    n = len(A)
    return tuple(rank(col ^ ((d >> j & 1) << j) for j, col in enumerate(A))
                 for d in range(1 << n))


def doubled(A):
    """Columns of I + U A U^T."""
    n = len(A)
    return tuple((1 << j) ^ expand(A[j // 2], n) for j in range(2*n))


def pair_flip(d, n):
    return tuple(j ^ (d >> (j // 2) & 1) for j in range(2*n))


def component_count(p, n):
    remaining = set(range(n))
    c = 0
    while remaining:
        c += 1
        todo = [remaining.pop()]
        while todo:
            i = todo.pop()
            for j in (p[2*i] // 2, p[2*i+1] // 2):
                if j in remaining:
                    remaining.remove(j)
                    todo.append(j)
    return c


def geometry(n):
    """Compute permutation data independently of A."""
    flips = [pair_flip(d, n) for d in range(1 << n)]
    costs = []
    for p in permutations(range(2*n)):
        P = tuple(1 << j for j in p)
        d = n - component_count(p, n)
        S = tuple(rank(c ^ (1 << i) for c, i in zip(P, q)) for q in flips)
        # Images of the n paired vectors under I-P.
        imgs = [P[2*i] ^ P[2*i+1] ^ (3 << (2*i)) for i in range(n)]
        assert rank(imgs) == d
        pairwise = all(p[2*i] // 2 == p[2*i+1] // 2 for i in range(n))
        # Check the distinction between a whole-pair permutation and a split.
        assert min(S) <= 2*d
        assert (min(S) == 2*d) == pairwise
        witnesses = [x for x, score in enumerate(S) if score == 2*d]
        if d and pairwise:
            assert any((x ^ y).bit_count() == 2 for x, y in combinations(witnesses, 2))
        costs.append((P, d, tuple(t - 2*d for t in S)))
    return costs


def select_codes(n):
    if n < 4:
        return range(1 << (n*n))
    # The all-zero and all-one matrices, identity, the two shifts,
    # a directed cycle and deterministic random examples.
    I = sum(1 << (j*n+j) for j in range(n))
    cycle = sum(1 << (j*n+(j+1) % n) for j in range(n))
    # The extra matrix (14,12,11,3) has optimal masks 5 and 10, distance four.
    rng = Random(0xC016)
    return sorted({0, (1 << (n*n))-1, I, I << 1 & ((1 << (n*n))-1),
                   I >> 1, cycle, 15310} | {rng.randrange(1 << (n*n)) for _ in range(14)})


def partitions(n):
    """Set partitions of n indices, represented by tuples of bit masks."""
    if n == 0:
        yield ()
        return
    flag = 1 << (n-1)
    for previous in partitions(n-1):
        yield previous + (flag,)
        for i, part in enumerate(previous):
            yield previous[:i] + (part | flag,) + previous[i+1:]


def grouped_count(A, optimum):
    """Count from compressed diagonal problems, with no permutation enumeration."""
    n = len(A)
    total = 0
    for blocks in partitions(n):
        c = len(blocks)
        B = []
        ways = 1
        for part in blocks:
            w = part.bit_count()
            ways *= (2**(w-1)) * factorial(w-1)
            summed = 0
            for i, col in enumerate(A):
                if (part >> i) & 1:
                    summed ^= col
            B.append(sum(((summed & b).bit_count() % 2) << i
                         for i, b in enumerate(blocks)))
        scores = diagonal_costs(B)
        minimum = 2*(n-c) + min(scores)
        assert minimum >= optimum
        if minimum == optimum:
            total += ways * scores.count(min(scores))
    return total


def comparison(n):
    data = geometry(n)
    codes = select_codes(n)
    guarded = nonunique = extra = 0
    largest_ratio = (0, 1)
    for code in codes:
        A = matrix(code, n)
        G = doubled(A)
        assert rank(G) == 2*n
        diag = diagonal_costs(A)
        optimum = min(diag)
        good = [d for d, cost in enumerate(diag) if cost == optimum]
        protected = all((x ^ y).bit_count() >= 3 for x, y in combinations(good, 2))
        guarded += protected
        nonunique += protected and len(good) > 1
        best, count = 2*n+1, 0
        for P, d, offsets in data:
            cost = rank(c ^ p for c, p in zip(G, P))
            # All Q, including ones that make no particular choice of cycles.
            assert all(qcost <= cost + offset for qcost, offset in zip(diag, offsets))
            if cost < best:
                best, count = cost, 1
            elif cost == best:
                count += 1
            if cost == optimum:
                assert min(offsets) == 0
                if protected:
                    assert d == 0
        assert best == optimum and count >= len(good)
        assert count == grouped_count(A, optimum)
        assert (count - len(good)) % 2 == 0
        if n == 3 and code == 78:
            assert optimum == 2 and good == [0, 1, 6] and count == 5
        if n == 4 and code == 15310:
            assert optimum == 2 and good == [5, 10] and count == 2
        if protected:
            assert count == len(good)
        extra += count > len(good)
        if count * largest_ratio[1] > len(good) * largest_ratio[0]:
            largest_ratio = (count, len(good))
    print(f"n={n}: {len(codes)} matrices x {len(data)} permutations x {2**n} paired choices.")
    print(f"  distance guard {guarded}, including {nonunique} with multiple solutions.")
    print(f"  extra optimal permutations on {extra} matrices, "
          f"largest count ratio {largest_ratio[0]}/{largest_ratio[1]}.")


if __name__ == "__main__":
    for size in range(1, 5):
        comparison(size)
    print("All rank, guard, parity and partition-count checks passed.")
