"""Finite tests for the rank criterion, the fourth observation and exact counting.

Subgroups of the binary three-space are bit masks of vectors. A family is a
tuple of such masks. The integer moments at q = u/v are scaled by v**3.
No external packages are needed.
"""
from functools import lru_cache
from itertools import combinations


def points(mask):
    return [i for i in range(8) if mask >> i & 1]


def sum_space(x, y):
    return sum(1 << t for t in {i ^ j for i in points(x) for j in points(y)})


ZERO = 1
SPACE = tuple(x for x in range(1, 256, 2) if sum_space(x, x) == x)
assert len(SPACE) == 16
JOIN = {(x, y): sum_space(x, y) for x in SPACE for y in SPACE}
RANK = {x: x.bit_count().bit_length() - 1 for x in SPACE}


def sum_all(family):
    s = ZERO
    for x in family:
        s = JOIN[s, x]
    return s


def scalar(family):
    increments = 0
    for x in family:
        past = sum_all(y for y in family if y != x and x & y == y)
        increments += RANK[x] - RANK[past]
    return increments - RANK[sum_all(family)]


def meet_closed():
    # Proper subspaces precede their superspaces in the integer order.
    lists = [()]
    for x in SPACE:
        lists += [a + (x,) for a in lists if all((x & y) in a for y in a)]
    return lists


def join_closure(family):
    joins = {ZERO}
    for x in family:
        joins.update([JOIN[x, y] for y in joins])
    return joins


def lattice(joins):
    current = joins
    while True:
        larger = current | {a & b for a in current for b in current}
        larger.update([JOIN[a, b] for a in larger for b in larger])
        if larger == current:
            return tuple(sorted(current))
        current = larger


@lru_cache(None)
def distributive(terms):
    return all(x & JOIN[y, z] == JOIN[x & y, x & z]
               for x in terms for y in terms for z in terms)


def direct(family, u, v):
    """Boolean inversion. Return minus the derivative at 1 and masses at u/v."""
    sums = [ZERO]
    for x in family:
        sums += [JOIN[x, y] for y in sums]
    w = [-RANK[x] for x in sums]
    mass = [u**(-t) * v**(3+t) for t in w]
    for j in range(len(family)):
        bit = 1 << j
        for i in range(len(w)):
            if i & bit == 0:
                w[i] -= w[i | bit]
                mass[i] -= mass[i | bit]
    assert sum(mass) == v**3
    return w, mass


def compressed(joins, u, v):
    # If a success set spans H, every listed subspace in H is forced.
    # Invert on distinct spans instead of repeating equal rows.
    w, mass = {}, {}
    for x in sorted(joins, reverse=True):
        larger = [y for y in w if x & y == x]
        r = RANK[x]
        w[x] = -r - sum(w[y] for y in larger)
        mass[x] = u**r * v**(3-r) - sum(mass[y] for y in larger)
    return w, mass


def compare_inversions():
    count = 0
    bad = []
    for size in range(5):
        for a in combinations(SPACE, size):
            w, mass = direct(a, 3, 4)
            joins = join_closure(a)
            c, m = compressed(joins, 3, 4)
            for x in joins:
                z = sum(1 << i for i, y in enumerate(a) if y & x == y)
                assert (w[z], mass[z]) == (c[x], m[x])
                w[z] = mass[z] = 0
            assert not any(w) and not any(mass)
            if min(m.values()) < 0:
                bad.append(frozenset(a))
            count += 1
    print(count, 'families of size at most four agree under both inversions')
    return bad


def test_lattices(bad):
    lists = meet_closed()
    good = 0
    lattices = {}
    for a in lists:
        joins = join_closure(a)
        lat = lattice(joins)
        gap = scalar(a)
        assert gap >= 0
        # q=9/10 exceeds 1-1/3**2. The full success set is excluded
        # from the nonnegativity criterion for W.
        w, mass = compressed(joins, 9, 10)
        del w[sum_all(a)]
        ok = (gap == 0)
        assert ok == all(c >= 0 for c in w.values())
        assert ok == (min(mass.values()) >= 0) == distributive(lat)
        good += int(ok)
        lattices[lat] = ok
    for lat, ok in lattices.items():
        assert ok == (not any(a.issubset(lat) for a in bad))
    print(len(lists), 'meet-closed families,', good,
          'with equality, nonnegative W and a law at q=9/10')
    print(len(lattices), 'generated lattices checked by subfamilies of at most four at q=3/4')


def counterexample():
    plane = lambda normal: sum(1 << t for t in range(8)
                               if (normal & t).bit_count() % 2 == 0)
    axes = tuple(map(plane, (1, 2, 4)))
    planes = tuple(map(plane, (1, 2, 3)))
    j = planes[0] & planes[1]
    assert j == planes[0] & planes[2] == planes[1] & planes[2]
    family = (j,) + planes
    for triple in combinations((ZERO,) + family + (255,), 3):
        assert min(direct(triple, 3, 4)[0][:-1]) >= 0
    for u in range(1, 12):
        v = 12
        assert direct(axes, u, v) == direct(planes, u, v)
        _, mass = direct(family, u, v)
        assert mass[1] == u*(v-u)*(v-2*u)
        assert (min(mass) >= 0) == (2*u <= v)
    assert scalar(family) == 1
    print('Every triple in the six-element lattice passes. The four-event atom is q(1-q)(1-2q).')


def blown_up_count(n, edges, b):
    """Independent deletion recurrence on the enlarged graph."""
    blocks = [((1 << b) - 1) << (i*b) for i in range(n)]
    nbr = [0] * (n*b)
    for i, j in edges:
        for k in range(b):
            nbr[b*i+k] |= blocks[j]
            nbr[b*j+k] |= blocks[i]

    @lru_cache(None)
    def count(mask):
        if not mask:
            return 1
        vertex = mask.bit_length() - 1
        rest = mask ^ (1 << vertex)
        return count(rest) + count(rest & ~nbr[vertex])
    answer = count((1 << (n*b))-1)
    count.cache_clear()
    return answer


def digits():
    graphs = 0
    for n in range(1, 6):
        pairs = tuple(combinations(range(n), 2))
        b = n+1
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            coeff = [0]*(n+1)
            for s in range(1 << n):
                if not any((s >> i) & (s >> j) & 1 for i, j in edges):
                    coeff[s.bit_count()] += 1
            total = blown_up_count(n, edges, b)
            alpha = max(i for i, v in enumerate(coeff) if v)
            assert 2**(alpha*(b-1)) <= total <= 2**(alpha*b+n)
            for v in coeff:
                total, digit = divmod(total, 2**b - 1)
                assert v == digit
            assert total == 0
            graphs += 1
    print(graphs, 'labelled simple graphs on one to five vertices, all independent-set digits recovered')


if __name__ == '__main__':
    test_lattices(compare_inversions())
    counterexample()
    digits()
