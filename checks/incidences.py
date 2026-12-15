"""Finite checks for the fourteen arrows through P^3 in characteristic two.

The exceptional pullback is computed on all 256 monomials of P^2.
For the 105 segments we test every cut by the Horn inequalities in
sizes 3, 6 and 3. Direct sum gives each individual matrix triple.
No choices of matrices for different cuts are identified in this test.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb

from horn import violation

N = 4
lines = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0),
         (1, 0, 1), (0, 1, 1), (1, 1, 1))
planes = ((0, 0, 1), (0, 1, 0), (1, 0, 0), (1, -1, 0),
          (1, 0, -1), (0, 1, -1), (-1, -1, 1))


def multiply(a, b):
    """Products of monomial supports over F_2 in F_2[t,s]/(t^4,s^4)."""
    result = set()
    for (i, j), (k, ell) in product(a, b):
        if i + k < 4 and j + ell < 4:
            result.symmetric_difference_update({(i + k, j + ell)})
    return result


def special_rank(n):
    """Compute the binary logarithm of the image order of [n] on P."""
    t, s = {(1, 0)}, {(0, 1)}
    x, y = set(), set()
    for _ in range(n):
        x, y = x ^ t, y ^ s ^ multiply(x, t)
    powers = []
    for z in (x, y):
        a = [{(0, 0)}]
        for _ in range(3):
            a.append(multiply(a[-1], z))
        powers.append(a)
    pivots = {}
    for left, right in product(*powers):
        col = multiply(left, right)
        while col:
            pivot = max(col)
            if pivot not in pivots:
                pivots[pivot] = col
                break
            col ^= pivots[pivot]
    rank = len(pivots).bit_length() - 1
    assert len(pivots) == 2**rank
    return rank


def incidences():
    # Mod 2 any two distinct rows, or two distinct columns, are independent.
    for family in (lines, planes):
        assert {tuple(a % 2 for a in v) for v in family} == set(lines)
    ranks = [special_rank(n) for n in range(5)]
    assert ranks == [0, 4, 1, 4, 0]
    table = {}
    for i, x in enumerate(lines, 1):
        for j, row in enumerate(planes, 1):
            value = sum(a * b for a, b in zip(x, row)) % 4
            table[i, j] = ranks[value]
    assert Counter(table.values()) == {0: 20, 1: 1, 4: 28}
    assert table[4, 7] == 1
    assert all(sum(table[i, j] != 4 for j in range(1, 8)) == 3
               for i in range(1, 8))
    print('49 pairings modulo 4. Special log ranks 0, 1, 4 occur 20, 1, 28 times.')
    return table


def exceptional(shift):
    """Smith valuations for (t,s,w,v) -> (r^(shift+1)(t,s),
    pi^(shift+1) w, pi^(2 shift)(t^2 + pi^2 v)) on coordinate functions.

    The powers of s and w and the weighted degree i+2l in t,v are fixed
    on every term of the pullback. Each block has size one or two.
    Store nonzero entries as powers of pi. The determinants below use
    exact cancellation in F_2[pi], without a precision cutoff.
    """
    blocks = defaultdict(list)
    for i, j, k, ell in product(range(4), repeat=4):
        blocks[j, k, i + 2*ell].append((i, ell))
    answer = []
    for (j, k, degree), basis in blocks.items():
        entries = {}
        for col, (i, ell) in enumerate(basis):
            for a in range(ell + 1):
                b = i + 2*(ell - a)
                if b >= 4 or comb(ell, a) % 2 == 0:
                    continue
                assert b + 2*a == degree
                row = basis.index((b, a))
                entries[row, col] = (shift+1)*(i+2*j+k) + 2*shift*ell + 2*a
        first = min(entries.values())
        answer.append(first)
        if len(basis) == 1:
            continue
        assert len(basis) == 2
        # A bit at d represents the coefficient of pi^d.
        det = 0
        for a, b in ((0, 1), (1, 0)):
            if (a, 0) in entries and (b, 1) in entries:
                det ^= 1 << (entries[a, 0] + entries[b, 1])
        assert det
        answer.append((det & -det).bit_length() - 1 - first)
    assert len(answer) == 256
    return sorted(answer)


def check_exceptional():
    for ell in (0, *range(2, 15)):
        h = N*ell
        exponents = (h+1, h+1, 2*h, 2*h+2, 2*h+2, 2*h+4, 4*h+4, 4*h+4)
        sums = [0]
        for d in exponents:
            sums += [s+d for s in sums]
        assert exceptional(h) == sorted(sums)
    print('Exceptional pullback on P^2. All 256 Smith exponents agree at 14 shifts.')


def profile(i, j, table):
    """Vertices run from -7 to 7. The common middle has index zero."""
    if i == 0 or j == 0:
        base = (0, 1, 1)
    elif i*j > 0:
        base = (-1, 0, 1)
    else:
        base = {0: (1, 1, 2), 1: None, 4: (0, 2, 2)}[table[-i, j]]
    if base is None:
        raw = ((1, 1, 2), (0, 2, 2, 4, 4, 4), (4, 4, 8))
    else:
        raw = (base, tuple(2*d for d in base for _ in range(2)),
               tuple(4*d for d in base))
    shifted = tuple(tuple(d + N*(j-i)*scale for d in band)
                    for scale, band in zip((1, 2, 4), raw))
    assert all(band[0] >= 0 and tuple(sorted(band)) == band for band in shifted)
    assert all(x[-1] < y[0] for x, y in zip(shifted, shifted[1:]))
    if i <= 0 <= j:
        expected = 4 if i*j == 0 else table[-i, j]
        assert sum(band.count(0) for band in raw) == expected
        assert raw[1].count(0) == {0: 0, 1: 1, 4: 2}[expected]
    return shifted


def check_cuts(table):
    vertices = range(-7, 8)
    profiles = {(i, j): profile(i, j, table) for i, j in combinations(vertices, 2)}
    tests = 0
    for i, j, k in combinations(vertices, 3):
        for a, b, c in zip(profiles[i, j], profiles[j, k], profiles[i, k]):
            assert sum(a) + sum(b) == sum(c)
            failure = violation(a, b, c)
            assert failure is None, (i, j, k, a, b, c, failure)
            tests += 1
    assert len(profiles) == 105 and tests == 3*455
    print('N = 4. All 105 segments have strict gaps after entries 3 and 9.')
    print('All 455 cuts pass 1,365 Horn tests on the three blocks.')


if __name__ == '__main__':
    comparison = incidences()
    check_exceptional()
    check_cuts(comparison)
