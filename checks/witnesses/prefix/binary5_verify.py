"""Universal Rota prefixes over GF(2) in dimension five. No dependencies or data files."""
from collections import Counter
from functools import cache
from itertools import permutations, product

I = range(5)
P = list(permutations(I))


def bits(x):
    """Indices of set bits, starting at the least significant bit."""
    while x:
        yield (x & -x).bit_length() - 1
        x &= x - 1


def bases(prefix=(), span=1, start=1):
    if len(prefix) == 5:
        yield prefix
        return
    for x in range(start, 32):
        if not (span >> x & 1):
            larger = span | sum(1 << (x ^ y) for y in bits(span))
            yield from bases(prefix + (x,), larger, x+1)


def representatives():
    remaining = set(bases())
    assert len(remaining) == 83328
    maps = [[sum(1 << p[i] for i in bits(x)) for x in range(32)] for p in P]
    for B in sorted(remaining):
        if B in remaining:
            for f in maps:
                remaining.discard(tuple(sorted(f[x] for x in B)))
            yield B
    assert not remaining


@cache
def partial(word):
    """All admissible marked slots s<4 and corresponding indices of the projector."""
    out = []
    for s in range(4):
        missing = set(I) - set(word[:s] + word[s+1:])
        if len(missing) == 1:
            out.append((s, word[s], next(iter(missing))))
    return out


def raw_tests():
    """For each Z coordinate word, the 16 bilinear forms encoded as 625 bits each."""
    D = {}
    for h in P:
        if any(i == h[i] for i in I):
            continue
        options = [permutations(set(I) - {i, h[i]}) for i in I]
        for rows in product(*options):
            x, y, z = zip(*rows)
            forms = D.setdefault(z, [0]*16)
            for s, i, j in partial(x):
                for t, k, l in partial(y):
                    forms[4*s+t] ^= 1 << (25*(5*i+j) + 5*k+l)
    return {z: [(i, r) for i, r in enumerate(forms) if r]
            for z, forms in D.items() if any(forms)}


def tests(Z, D):
    """Evaluate the tests on all permutations of Z, retaining a basis of their span."""
    pivots = {}
    for p in P:
        rows = [0]*16
        for z in product(*(bits(Z[i]) for i in p)):
            for i, r in D.get(z, ()):
                rows[i] ^= r
        for r in rows:
            while r:
                k = r.bit_length()-1
                if k in pivots:
                    r ^= pivots[k]
                else:
                    pivots[k] = r
                    break
    return list(pivots.values())


def dot(x, y):
    return (x & y).bit_count() % 2


# A vertex represents the projector x*u, where u(x)=1.
projectors = [(x, u) for x in range(1, 32) for u in range(1, 32) if dot(x, u)]
assert len(projectors) == 496
ALL = (1 << len(projectors)) - 1
marks = [[5*i+j for i in bits(x) for j in bits(u)] for x, u in projectors]
entry_masks = [sum(1 << a for a, S in enumerate(marks) if i in S)
               for i in range(25)]
orthogonal = [sum(1 << b for b, (y, v) in enumerate(projectors)
                  if not dot(x, v) and not dot(y, u)) for x, u in projectors]


def allowed(Q):
    """N[a] gives all second projectors on which every test paired with a vanishes."""
    N = [ALL]*496
    for row in Q:
        vals = [0]*25
        for j in bits(row):
            vals[j//25] ^= entry_masks[j % 25]
        for a, support in enumerate(marks):
            forbidden = 0
            for i in support:
                forbidden ^= vals[i]
            N[a] &= ~forbidden
    return N


def has_frame(S, n=5):
    """Does S contain n mutually orthogonal projectors?"""
    if n == 0:
        return True
    while S.bit_count() >= n:
        i = (S & -S).bit_length()-1
        S &= S-1
        if has_frame(S & orthogonal[i], n-1):
            return True
    return False


def survivors(N):
    # The allowed relation is symmetric because swapping the two marked bases
    # and swapping the marked slots preserves the collection of tests.
    S = ALL
    counts = []
    while S:
        nxt = sum(1 << i for i in bits(S) if has_frame(S & N[i]))
        assert nxt != S
        S = nxt
        counts.append(S.bit_count())
    return tuple(counts)


def verify():
    D = raw_tests()
    assert len(D) == 764
    seen = Counter()
    for Z in representatives():
        Q = tests(Z, D)
        seen[survivors(allowed(Q))] += 1
    assert sum(seen.values()) == 885
    print("Every orbit pruned to zero.")
    print("Numbers remaining after successive rounds and orbit frequencies")
    for k, v in sorted(seen.items()):
        print(k, v)


if __name__ == "__main__":
    verify()
