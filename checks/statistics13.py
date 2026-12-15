"""Finite checks for Statistics13. Standard Python 3.10 or newer."""
from functools import lru_cache
from itertools import product


def parity(i):
    return i.bit_count() & 1


def walsh(s):
    a = list(s)
    step = 1
    while step < len(a):
        for j in range(len(a)):
            if j & step:
                a[j - step], a[j] = a[j - step] + a[j], a[j - step] - a[j]
        step *= 2
    return a


def all_fibres(n):
    # Every atom for one parity, including the constant zero.
    return {sum(1 << x for x in range(n) if parity(a & x) == b)
            for a in range(n) for b in range(2)}


def sharp():
    n = 8
    atoms = all_fibres(n)
    pairs = {i & j for i in atoms for j in atoms}
    cuts = [tuple(x for x in range(n) if a >> x & 1) for a in pairs]
    equal = 0
    for d in product(range(-1, 2), repeat=n):
        if not any(d):
            continue
        bound = max(abs(sum(d[x] for x in cut)) for cut in cuts)
        norm = sum(map(abs, d))
        assert norm <= 4 * bound
        f = walsh(d)
        B = {a for a in range(n) if f[a]}
        matches = (norm == 8 and len(B) == 4 and
                   all(abs(f[a]) == 4 for a in B) and
                   all(a ^ b not in B for a in B for b in B))
        assert matches == (norm == 4 * bound)
        equal += matches
    assert equal == 56
    print("Three-bit two-equation bound: 6560 nonzero signed masses, 56 equalities.")


def signs(r, h):
    m = (1 << r) - 1
    vals = []
    for word in range(2 << (2*r)):
        x, y, z = word & m, (word >> r) & m, word >> (2*r)
        vals.append((-1) ** (z ^ parity(x & y) ^ ((h >> x) & 1)))
    return vals


def adaptive(r, h):
    f = signs(r, h)
    n = len(f)
    cuts = tuple(sum(1 << x for x in range(n) if parity(a & x))
                 for a in range(1, n))

    @lru_cache(None)
    def best(mask, depth):
        if depth == 0:
            return abs(sum(s for x, s in enumerate(f) if (mask >> x) & 1))
        return max(best(mask & a, depth - 1) + best(mask & ~a, depth - 1)
                   for a in cuts)

    full = (1 << n) - 1
    assert best(full, 0) == 0
    for d in range(1, r + 2):
        assert best(full, d) == n >> (r + 1 - d)


def fixed(r, h):
    f = signs(r, h)
    n = len(f)
    spans = {frozenset({0})}
    for d in range(1, 2*r + 2):
        spans = {U.union(x ^ v for x in U)
                 for U in spans for v in range(1, n) if v not in U}
        best = 0
        for U in spans:
            hist = {}
            for x, sx in enumerate(f):
                key = tuple(parity(a & x) for a in U)
                hist[key] = hist.get(key, 0) + sx
            best = max(best, sum(map(abs, hist.values())))
        assert best == n >> (r - (d - 1)//2)


def four_parities():
    # r=3. Every rank-four list that can see z selects an affine 3-flat
    # among the 64 possible (a,b). Build all such flats, then group by
    # identical projected b lists and inner-product masks.
    spans = {frozenset({0})}
    for _ in range(3):
        spans = {U.union(x ^ v for x in U)
                 for U in spans for v in range(1, 64) if v not in U}
    assert len(spans) == 1395
    flats = 0
    parities = set()
    for U in spans:
        for base in range(64):
            if min(base ^ v for v in U) != base:
                continue
            q, mask = 0, 0
            for v in U:
                a, b = divmod(base ^ v, 8)
                q ^= parity(a & b)
                mask ^= 1 << b
            parities.add((q, mask))
            flats += 1
    assert flats == 11160 and parities == {(0, 0), (0, 255)}
    for h in range(256):
        # Odd sign patterns are exactly those attaining the larger bias.
        odd = any(q ^ parity(h & mask) for q, mask in parities)
        assert odd == bool(parity(h))
    # r=4. Directly compare the cube test against algebraic normal form.
    for h in range(65536):
        coef = h
        for i in range(4):
            step = 1 << i
            lo = sum(1 << j for j in range(16) if not (j & step))
            coef ^= (coef & lo) << step
        high = any(coef >> j & 1 for j in range(16) if j.bit_count() >= 3)
        cube = any(parity(h & sub) for sub in
                   (0xAAAA, 0x5555, 0xCCCC, 0x3333,
                    0xF0F0, 0x0F0F, 0xFF00, 0x00FF))
        assert cube == high
    print("Four parities: 11160 Fourier flats, all 256 and 65536 truth tables at r=3,4.")


def cubic():
    def h(x):
        return int(x == 7)

    def decision(y):
        return int(sum((-1)**(h(x) ^ parity(x & y)) for x in range(8)) < 0)

    assert max(sum(map(abs, walsh(s))) for s in product((-1, 1), repeat=8)) == 20
    for x, y in product(range(8), repeat=2):
        advantage = 0
        for a, c in product(range(8), repeat=2):
            def mx(w):
                # (a_3 w_2 + a_2 w_3, a_1 w_3, 0)
                return ((((a >> 2) & (w >> 1)) ^ ((a >> 1) & (w >> 2))) & 1
                        | (((a & (w >> 2)) & 1) << 1))

            def adjust(w, u):
                return (parity(w & u) ^ parity((w ^ a) & (u ^ mx(w) ^ c))
                        ^ h(w) ^ h(w ^ a))

            assert adjust(x, y) == (adjust(0, 0)
                                      ^ adjust(x & 1, 0) ^ adjust(x & 2, 0)
                                      ^ adjust(x & 4, 0) ^ adjust(0, y))
            bit = adjust(x, y) ^ decision(y ^ mx(x) ^ c)
            advantage += (-1)**(bit ^ parity(x & y) ^ h(x))
        assert advantage == 20
    print("Cubic four-query bias: 20/64 on every input.")


def verifier():
    # All 2-bit instances and 2-bit witnesses. Average over y by counting.
    for V in range(1 << 16):
        signed = [sum((-1)**((V >> (4*x+w)) & 1) for w in range(4))
                  for x in range(4)]
        row = walsh(signed)
        for v in range(4):
            tally = sum((16 + (-1)**parity(v & y) * row[y])//2
                        for y in range(4))
            witnesses = sum((V >> (4*v+w)) & 1 for w in range(4))
            assert tally == 40 - 4 * witnesses
    print("Zero-probability identity: 65536 two-bit verifier tables.")


def quotient_orbits():
    # R = F_2[t]/(t^2), one specified coefficient and two free positions.
    # Enumerate the actual automorphism action using all invertible tail blocks.
    R = range(4)

    def mul(a, b):
        return ((a*b) & 1) ^ ((a * (b & 1) ^ b * (a & 1)) & 2)

    invertible = [(i, j, k, l) for i, j, k, l in product(R, repeat=4)
                  if (i*l ^ j*k) & 1]
    groups = {}
    for a, b, c in product(R, repeat=3):
        ideal = frozenset(mul(b, i) ^ mul(c, j) for i, j in product(R, repeat=2))
        groups.setdefault((ideal, min(a ^ x for x in ideal)), set()).add((a,b,c))
    assert len(groups) == 7
    for group in groups.values():
        a, b, c = min(group)
        actual = {(a ^ mul(b, d) ^ mul(c, e), mul(b, i) ^ mul(c, k),
                   mul(b, j) ^ mul(c, l))
                  for i,j,k,l in invertible for d,e in product(R, repeat=2)}
        assert actual == group
    print("Dual-number free module: all 64 outputs lie in the seven predicted orbits.")


if __name__ == "__main__":
    quotient_orbits()
    sharp()
    four_parities()
    cubic()
    for size in (1, 2):
        for truth in range(1 << (1 << size)):
            adaptive(size, truth)
            fixed(size, truth)
    print("Optimal adaptive scores: all 20 h at r=1,2; fixed scores for the same 20 functions.")
    verifier()
