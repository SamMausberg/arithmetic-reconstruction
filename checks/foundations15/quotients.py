"""Compare cube defects, subgroup distributivity, and invariant spaces over F_2.

Run directly with Python >= 3.10. Elements of F_2^n are n-bit integers.
A function on F_2^n is a 2^n-bit vector in the point basis.
"""
from functools import lru_cache
from itertools import combinations, chain
from random import Random


@lru_cache(None)
def join(a, b):
    return frozenset(x ^ y for x in a for y in b)


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            b = x.bit_length()
            if b not in pivots:
                pivots[b] = x
                break
            x ^= pivots[b]
    return len(pivots)


def dim(h):
    assert len(h).bit_count() == 1
    return len(h).bit_length() - 1


def spaces(n):
    v = frozenset(range(1 << n))
    h = {frozenset([0])}
    for i in range(n):
        h |= {join(u, frozenset([0,x])) for u in h if dim(u) == i for x in v-u}
    return v, sorted(h, key=lambda s:(len(s), sorted(s)))


def distributive(subgroups):
    h = set(subgroups)
    while True:
        more = {z for x,y in combinations(h,2) for z in (x & y, join(x,y))} - h
        if not more:
            break
        h.update(more)
    return all((join(x,y) & z) == join(x & z, y & z)
               for x,y in combinations(h,2) for z in h)


def cube(v, family):
    sub = [frozenset([0])]
    for k in family:
        sub.extend([join(k, h) for h in sub])
    cap = 0
    for s, h in enumerate(sub):
        z = v
        for i in range(len(family)):
            if not s >> i & 1:
                z = z & sub[s | 1<<i]
        cap += dim(z) - dim(h)
    return cap - dim(v), sub


def experiment(n, rng=None):
    v, h = spaces(n)
    # Indicators of cosets are a basis of the regular invariants.
    rows = {u:{sum(1 << (x^y) for y in u) for x in v} for u in h}

    @lru_cache(None)
    def span(sub):
        return rank(chain.from_iterable(rows[x] for x in sub))

    def coordinates(closed):
        # Independent test: choose complements in every intersection.
        # They span by induction. Directness is exactly this dimension check.
        return sum(len(rows[a])-span(frozenset(b for b in closed if a < b))
                   for a in closed) == len(v)

    tally = [0, 0, 0, 0]
    nontrivial = h[1:-1]
    if rng is None:
        cases = chain.from_iterable(combinations(nontrivial, t) for t in range(1,6))
    else:
        cases = (rng.sample(nontrivial, rng.randrange(3,6)) for _ in range(750))
    for family in cases:
        gap, sub = cube(v,family)
        assert gap >= 0
        assert (gap == 0) == coordinates(frozenset(sub)) == distributive(family)
        tally[0] += 1
        tally[1] += gap == 0
        if len(family) < 3:
            continue
        if len(family) > 3:
            # Test proper sublists and each single contraction.
            if any(cube(v,list(family[:j])+list(family[j+1:]))[0] or
                   cube(v,[join(k,x) for x in family if x != k])[0]
                   for j,k in enumerate(family)):
                continue
        expected = sum((-1)**(s.bit_count()+1)*len(rows[sub[s]]) for s in range(1,len(sub)))
        deficit = expected - span(frozenset(family))
        assert deficit == len(rows[sub[-1]]) * gap
        if len(family) == 3:
            x,y,z = family
            assert gap == dim(join(x,y) & z)-dim(join(x & z, y & z))
        tally[2] += 1
        tally[3] += gap > 0
    print(f"F2^{n}: {tally[0]} families, {tally[1]} distributive. "
          f"Exact defect checked on {tally[2]} families, {tally[3]} nonzero.")


if __name__ == "__main__":
    experiment(3)
    experiment(4, Random(15041))
