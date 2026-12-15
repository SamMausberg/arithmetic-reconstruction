"""Finite checks for Two bases after a deletion. Standard library, no randomness.

Enumerate all subspace tuples, using actual tensor ranks and membership
of every nonzero vector. Compare to independent enumeration of scalar
optima and disjoint packings. Also charge the widths of the middle blocks
of a saturated chain of optima.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product


def rank(rows, p):
    pivots = {}
    for v in rows:
        for i in range(len(v)):
            x = v[i]
            if not x:
                continue
            if i not in pivots:
                s = pow(x, -1, p)
                pivots[i] = tuple(s * z % p for z in v)
                break
            v = tuple((z - x * y) % p for z, y in zip(v, pivots[i]))
    return len(pivots)


@lru_cache(None)
def spaces(p, b):
    # Enumerate bases from projective points, deduplicate by vector sets.
    points = [v for v in product(range(p), repeat=b)
              if next((x for x in v if x), 0) == 1]
    table = {}
    for d in range(b + 1):
        for rows in combinations(points, d):
            if rank(rows, p) == d:
                vectors = frozenset(tuple(sum(x*y for x, y in zip(c, col)) % p
                                          for col in zip(*rows)) if rows else (0,)*b
                                    for c in product(range(p), repeat=d))
                table[vectors] = rows
    sets = list(table)
    sums = [[next(R for R in sets if S <= R and T <= R) for T in sets]
            for S in sets]  # ordered by dimension
    return sets, list(table.values()), sums


def scalar(A, p, q):
    n = len(A)
    subsets = [frozenset(i for i in range(n) if mask >> i & 1)
               for mask in range(1 << n)]
    r = {s: rank((A[i] for i in s), p) for s in subsets}
    d = {s: len(s) - q*r[s] for s in subsets}
    best = max(d.values())
    opt = {s for s in subsets if d[s] == best}
    L, U = frozenset.intersection(*opt), frozenset.union(*opt)
    blocks, prev = [], L
    while prev != U:
        nxt = min((s for s in opt if prev < s), key=lambda s: (len(s), sorted(s)))
        blocks.append(nxt - prev)
        prev = nxt
    ind = [s for s in subsets if r[s] == len(s)]
    pack = max((P for P in combinations_with_replacement(ind, q)
                if sum(map(len, P)) == len(frozenset.union(*P))),
               key=lambda P: sum(map(len, P)))
    Z = subsets[-1] - frozenset.union(*pack)
    assert len(Z) == best
    return best, opt, L, subsets[-1] - U, blocks, pack, Z


def check(A, p, b, q):
    best, opt, L, outside, blocks, pack, Z = scalar(A, p, q)
    sets, bases, sums = spaces(p, b)
    dims = {len(s): len(B) for s, B in zip(sets, bases)}
    vectors = sets[-1] - {(0,) * b}
    n = len(A)
    tensor = [[tuple(tuple(x*y % p for x in a for y in v) for v in B)
               for B in bases] for a in A]
    count = zeros = both = 0
    for T in product(range(len(sets)), repeat=n):
        count += 1
        def image(S):
            return rank((row for i in S for row in tensor[i][T[i]]), p)
        h = image(range(n))
        gap = b*best - sum(len(bases[t]) for t in T) + q*h
        assert gap == (sum(b-len(bases[T[i]]) for i in Z)
                       + sum(h-image(J) for J in pack))
        optimal = all(frozenset(i for i in range(n) if v in sets[T[i]]) in opt
                      for v in vectors)
        assert (gap == 0) == optimal
        zeros += optimal

        # The zero gap and gap >= b cases are immediate. Otherwise test
        # all possible W and D until restriction and quotient succeed.
        if 0 < gap < b:
            def exact(R, source):
                return all(frozenset(i for i, t in enumerate(T) if v in source[t])
                           in opt for v in R)
            assert any(exact(W & vectors, sets) for W in sets
                       if b-dims[len(W)] <= gap)
            assert any(exact(vectors - D, sums[i]) for i, D in enumerate(sets)
                       if dims[len(D)] <= gap)

        def meet(S):
            return dims[len(sets[-1].intersection(*(sets[T[i]] for i in S)))]
        def join(S):
            return rank((v for i in S for v in bases[T[i]]), p)
        low, high = b - meet(L), join(outside)
        both += int(low > 0 and high > 0 and bool(blocks))
        assert gap >= low + high + sum(join(D)-meet(D) for D in blocks)
    assert zeros
    return count, zeros, both


def cases(p):
    # All two-row lists of length at most four up to scaling and ordering.
    points = [(0, 0), (0, 1)] + [(1, x) for x in range(p)]
    if p in (2, 3):
        for n in range(5):
            for A in combinations_with_replacement(points, n):
                for q in (1, 2, 3):
                    yield A, 2, q
    x, y, z = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    if p == 2:
        yield (x, x, y, (1, 1, 0)), 3, 2  # nested ties
        yield (x, x, y, y, z, z), 2, 2    # incomparable ties
        yield (x, x, x, y, y, z), 2, 2    # all three parts
        yield (x, y, z, (1, 1, 0), (1, 1, 0), (1, 0, 1), (1, 0, 1)), 2, 2
    if p == 5:
        yield ((0, 0), (1, 0), (2, 0), (1, 3)), 2, 2
        yield ((1, 0), (2, 0), (0, 1), (1, 3)), 2, 2


if __name__ == '__main__':
    for p in (2, 3, 5):
        tests = [check(A, p, b, q) for A, b, q in cases(p)]
        counts, zeros, both = map(sum, zip(*tests))
        assert both
        print('F_%d, %d cases, %d tuples, %d minimizers, %d with both losses and a tie'
              % (p, len(tests), counts, zeros, both))
