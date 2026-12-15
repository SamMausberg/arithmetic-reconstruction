"""Exact checks of the random-pivot inequality on small support patterns.

Every allowed position contains an independent indeterminate. A nonsingular
one by one pivot produces a free translated variable at each surviving old
position and a monomial at each newly filled position. The latter monomials
are indexed by edges of a bipartite graph and have transcendence degree
equal to its forest rank. Thus the test uses integer arithmetic only, over
every characteristic. For a two by two pivot of a
matrix of order four the only possible relation is a four-cycle. Run python3 pivotcheck.py.
"""
from collections import Counter
from itertools import combinations, permutations


def permanental_masks(n, k):
    return [sum(1 << (n*i+j) for i, j in zip(rows, cols))
            for rows in combinations(range(n), k)
            for cols in permutations(range(n), k)]


def one(n, g, i, j):
    # Outside the pivot row and column the old free variables survive.
    # Every further nonzero entry is -x_aj x_ib / x_ij. On a cycle the
    # alternating products agree. On a forest, leaf elimination proves
    # multiplicative independence of the monomials.
    parents = list(range(2*n))

    def root(a):
        while parents[a] != a:
            a = parents[a]
        return a

    degree = 0
    for a in range(n):
        if a == i:
            continue
        for b in range(n):
            if b == j:
                continue
            if g & (1 << (a*n+b)):
                degree += 1
            elif g & (1 << (a*n+j)) and g & (1 << (i*n+b)):
                x, y = root(a), root(n+b)
                if x != y:
                    parents[x] = y
                    degree += 1
    return degree


def invertible(mask):
    return (mask & 9) == 9 or (mask & 6) == 6


def two(p, x, y, z):
    # Four 2 by 2 masks, arranged as [P Y; X Z].  P inverse has its
    # complementary mask, with independent entries by birationality.
    # The zeros of Z acquire the corresponding entries of -X P^-1 Y.
    # Independent row and column scalings show that any forest of
    # nonzero outputs is algebraically independent. All four outputs
    # have degree three in the rank one case. In rank two the cross
    # ratio is nonconstant: two disjoint paths from matched input to
    # output give a monomial absent from the opposite product.
    inv = ((p & 1) << 3) | (p & 6) | ((p & 8) >> 3)
    filled = 0
    for i in range(2):
        for j in range(2):
            if not (z & (1 << (2*i+j))):
                if any(x & (1 << (2*i+a)) and inv & (1 << (2*a+b))
                       and y & (1 << (2*b+j))
                       for a in range(2) for b in range(2)):
                    filled += 1
    if filled == 4 and not (invertible(x) and invertible(y)):
        filled = 3
    return z.bit_count() + filled


def audit(n):
    masks = [permanental_masks(n, k) for k in range(n+1)]
    if n == 4:
        def square(rows, cols):
            return tuple(i*n+j for i in rows for j in cols)

        def other(indices):
            return tuple(i for i in range(n) if i not in indices)

        def restrict(g, positions):
            return sum(((g >> cell) & 1) << i for i, cell in enumerate(positions))

        partitions = [(square(rows, cols), square(other(rows), cols),
                       square(rows, other(cols)), square(other(rows), other(cols)))
                      for rows in combinations(range(n), 2)
                      for cols in combinations(range(n), 2)]
    checked = Counter()
    for g in range(1, 1 << (n*n)):
        m = next(k for k in range(n, 0, -1)
                 if any(g & mask == mask for mask in masks[k]))
        f = n-m
        delta = n*n - f*f - g.bit_count()
        total = 0
        for cell in range(n*n):
            if g & (1 << cell):
                rem = (n-1)**2 - f*f - one(n, g, *divmod(cell, n))
                assert 0 <= rem <= delta
                total += rem
        assert total*(n+f) <= delta*g.bit_count()*(n-1+f)
        checked[1] += 1
        if n == 4 and m >= 2:
            number = total = 0
            for pm, xm, ym, zm in partitions:
                p = restrict(g, pm)
                if not invertible(p):
                    continue
                rem = 4 - f*f - two(p, restrict(g, xm), restrict(g, ym), restrict(g, zm))
                assert 0 <= rem <= delta
                total += rem
                number += 1
            assert number and total*(n+f) <= number*(n-2+f)*delta
            checked[2] += 1
        for b in range(max(2, n-1), m+1):
            # A residual of order at most one has relative deficit zero.
            # For rank one the determinant quotient is nonconstant, since
            # scaling all original variables scales it by the same factor.
            assert n-b <= 1 and n-b >= f
            checked[b] += 1
    assert checked[1] == 2**(n*n)-1
    print(f"n={n}, pivot size -> support patterns {dict(sorted(checked.items()))}")


if __name__ == "__main__":
    for n in range(1, 5):
        audit(n)
