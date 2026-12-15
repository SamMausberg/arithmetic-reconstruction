#!/usr/bin/env python3
"""Finite checks for What survives a tensor power? Python 3.10+, no packages.

Binary vectors are integers. We test the actual tensor spaces by span
ranks and the greedy basis criterion, independently of the lifting proof.
No sample or enumeration here proves the general theorem.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from random import Random
from math import prod


def rows(vectors):
    basis = {}
    for x in vectors:
        while x:
            i = x.bit_length() - 1
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    for i in sorted(basis):
        for j in basis:
            if j > i and basis[j] >> i & 1:
                basis[j] ^= basis[i]
    return tuple(sorted(basis.values()))


@lru_cache(maxsize=20000)
def dual(d, sub):
    mask = (1 << d) - 1
    for x in sub:
        mask ^= 1 << (x.bit_length() - 1)
    result = []
    while mask:
        i = mask & -mask
        mask ^= i
        result.append(i | sum(1 << (x.bit_length() - 1) for x in sub if x & i))
    return rows(result)


@lru_cache(maxsize=20000)
def meet(d, a, b):
    if not a or not b:
        return ()
    if len(a) == d:
        return b
    if len(b) == d or a == b:
        return a
    return dual(d, rows(dual(d, a) + dual(d, b)))


def subsets(n):
    for size in range(1, n + 1):
        yield from combinations(range(n), size)


def intersections(d, family):
    dic = {(): tuple(1 << i for i in range(d))}
    for s in subsets(len(family)):
        dic[s] = meet(d, dic[s[:-1]], family[s[-1]])
    return dic


@lru_cache(maxsize=25000)
def common(d, family):
    # Greedily take the most memberships possible in a basis. For each
    # threshold k we can take rank(span of all k-wise intersections)
    # vectors with at least k memberships by nested basis extension.
    spaces = intersections(d, family)
    best = sum(len(rows(x for s in combinations(range(len(family)), r)
                        for x in spaces[s]))
               for r in range(1, len(family) + 1))
    return best == sum(map(len, family))


def coordinate(d, family):
    return common(d, tuple(sorted(family)))


def invariants(d, family):
    spaces = intersections(d, family)
    nerve = set()
    failures = set()
    for s in subsets(len(family)):
        if len(s) < 3:
            continue
        if spaces[s]:
            nerve.add(s)
        if not coordinate(d, tuple(family[i] for i in s)):
            failures.add(s)
    return nerve, failures


@lru_cache(maxsize=25000)
def tensor(a, e, b):
    return rows(sum(y << (e * i) for i in range(x.bit_length()) if x >> i & 1)
                for x in a for y in b)


def trial(d, a, e, b, extra=False):
    na, fa = invariants(d, a)
    nb, fb = invariants(e, b)
    expected = not ((na & fb) or (na & nb & fa))
    family = b
    size = e
    verdicts = []
    for n in range(1, len(a) + int(extra)):
        family = tuple(tensor(x, size, y) for x, y in zip(a, family))
        size *= d
        verdicts.append(coordinate(size, family))
        if n == 1:
            np, fp = invariants(size, family)
            assert np == na & nb
            assert np - fp == (na - fa) & (nb - fb)
    assert verdicts == sorted(verdicts) and verdicts[-1] == expected, (a, b, verdicts)
    return tuple(verdicts)


def plane():
    # Multisets quotient by permuting labels. Simultaneously permute the
    # three binary lines in each plane independently (GL(2,2) = S_3).
    subs = [(), (1,), (2,), (3,), (1, 2)]
    maps = [(0,) + s + (4,) for s in permutations(range(1, 4))]
    pairs = list(product(range(5), repeat=2))
    for r in (3, 4):
        seen, cases = set(), 0
        for z in combinations_with_replacement(pairs, r):
            if z in seen:
                continue
            seen.update(tuple(sorted((g[x], h[y]) for x, y in z))
                        for g in maps for h in maps)
            a = tuple(subs[i] for i, j in z)
            b = tuple(subs[j] for i, j in z)
            trial(2, a, 2, b, extra=True)
            cases += 1
        print(f'F2^2 x F2^2, m={r}: {25**r} labelled pairs in {cases} orbits passed')


def three_space():
    subs = sorted({rows(c) for r in range(4) for c in combinations(range(1, 8), r)})
    assert len(subs) == 16
    tests = 0
    for a in combinations_with_replacement(subs, 4):
        trial(3, a, 1, ((1,),)*4)
        tests += 1
    print(f'F2^3, unit context, m=4: {16**4} lists in {tests} multiset cases passed')
    rng = Random(180617)
    nontrivial = [s for s in subs if 0 < len(s) < 3]
    for r, repeat in ((4, 400), (5, 40)):
        for _ in range(repeat):
            a = tuple(rng.choice(nontrivial) for _ in range(r))
            b = tuple(rng.choice(subs) for _ in range(r))
            trial(3, a, 3, b)
        print(f'F2^3 x F2^3, m={r}: {repeat} seeded tests passed')


def mixed():
    rng = Random(171822)
    subs = sorted({rows(c) for r in range(4) for c in combinations(range(1, 8), r)})
    start = [x for x in subs if 0 < len(x) < 3]
    def draw(r):
        return tuple(rng.choice(start) for _ in range(r))
    hits = [0, 0]
    for i in range(320):
        m = 3 + i % 2
        library = [draw(m), draw(m)]
        b = draw(m) if i % 3 else ((1, 2, 4),) * m
        na, fa = set(), set()
        for a in library:
            n, f = invariants(3, a)
            na.update(n)
            fa.update(f)
        nb, fb = invariants(3, b)
        expected = not ((na & fb) or (na & nb & fa))
        hits[int(expected)] += 1
        all_words = True
        for word in combinations_with_replacement(library, m - 1):
            size, family = 3, b
            for a in word:
                family = tuple(tensor(x, size, y) for x, y in zip(a, family))
                size *= 3
            all_words &= coordinate(size, family)
        assert all_words == expected
    print(f'Mixed factors: {sum(hits)} seeded libraries passed, {hits[0]} with a failing word')


def det(matrix):
    a = [list(row) for row in matrix]
    m, old = len(a), 1
    for i in range(m - 1):
        assert a[i][i]  # Vandermonde prefixes
        for j in range(i + 1, m):
            for h in range(i + 1, m):
                t = a[j][h] * a[i][i] - a[j][i] * a[i][h]
                assert t % old == 0
                a[j][h] = t // old
        old = a[i][i]
    return a[-1][-1]


def degeneracy():
    tests = 0
    for w in ((1, 2, 4), (2, 3, 3, 7), (1, 5, 6, 8, 12), (9, 9, 11, 12, 12, 20)):
        d = len(w)
        for s in range(sum(w) + 2):
            base = 3 + s + sum(w)
            target = s + sum(base**i for i in range(1, d + 1))
            nodes = [base**i + b*x for i, x in enumerate(w, 1) for b in (0, 1)]
            zeros = 0
            for ts in combinations(nodes, d):
                matrix = [[t**i for t in ts] for i in range(d - 1)]
                matrix.append([t**d - target*t**(d-1) for t in ts])
                observed = det(matrix)
                assert observed == (sum(ts)-target) * prod(y-x for x, y in combinations(ts, 2))
                zeros += observed == 0
                tests += 1
            assert zeros == sum(sum(v) == s for r in range(d+1) for v in combinations(w, r))
    print(f'Integer reduction: {tests} exact determinant and all target multiplicity checks passed')


if __name__ == '__main__':
    plane()
    three_space()
    mixed()
    degeneracy()
