"""Finite checks for Low rank on the Boolean cube. Python 3 standard library."""
from collections import Counter
from itertools import combinations, product
from math import comb, gcd
from random import Random


def rank(rows, p):
    """Row rank by independent modular elimination."""
    basis = {}
    if p == 2:
        for x in rows:
            while x:
                i = x.bit_length() - 1
                if i not in basis:
                    basis[i] = x
                    break
                x ^= basis[i]
        return len(basis)
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            x = v[i]
            if not x:
                continue
            if i not in basis:
                inverse = pow(x, -1, p)
                basis[i] = [z * inverse % p for z in v]
                break
            v = [(a - x * b) % p for a, b in zip(v, basis[i])]
    return len(basis)


def degrees(n, d):
    return [x for x in range(1 << n) if x.bit_count() <= d]


def matrix_rank(y, labels, p):
    if p == 2:
        return rank((sum(y[a | b] << i for i, b in enumerate(labels))
                     for a in labels), p)
    return rank(([y[a | b] for b in labels] for a in labels), p)


def moments(points, weights, labels, p):
    return tuple(sum(w for a, w in zip(points, weights) if a & s == s) % p
                 for s in labels)


def candidates(n, d, p, regular=False):
    slots = degrees(n, 2 * d + regular)
    limit = (2 << d) - 3 + regular
    known = {}
    for r in range(min(limit, 1 << n) + 1):
        for points in combinations(range(1 << n), r):
            for weights in product(range(1, p), repeat=r):
                values = moments(points, weights, slots, p)
                assert values not in known
                known[values] = r
    return known


def check_exhaustive(n, d, p, regular=False):
    slots = degrees(n, 2 * d + regular)
    small, full = degrees(n, d - 1), degrees(n, d)
    large = degrees(n, d + 1)
    known = candidates(n, d, p, regular)
    counts = Counter()
    limit = (2 << d) - 3 + regular
    for values in product(range(p), repeat=len(slots)):
        y = dict(zip(slots, values))
        r = matrix_rank(y, full, p)
        if r > limit:
            continue
        if regular:
            # The old left kernel survives exactly when adjoining
            # all order-(d+1) columns preserves rank.
            if p == 2:
                rplus = rank((sum(y[a | b] << i for i, b in enumerate(large))
                              for a in full), p)
            else:
                rplus = rank(([y[a | b] for b in large] for a in full), p)
            if rplus != r:
                continue
        assert known.pop(values) == r
        if r < 1 << d:
            assert matrix_rank(y, small, p) == r
        counts[r] += 1
    assert not known
    assert all(counts[r] == comb(1 << n, r) * (p - 1) ** r for r in range(limit + 1))
    print("regular" if regular else "ordinary", "(n,d,p) =", (n, d, p),
          "moments =", p ** len(slots), "low ranks =",
          [counts[r] for r in range(limit + 1)])


def check_boundary():
    # Full (d+1)-cube. One rank is lost by alternating weights.
    # Over odd fields a one-point change restores maximal rank.
    for p in (2, 3, 5):
        for d in range(1, 6):
            points = list(range(2 << d))
            signs = [(-1)**x.bit_count() % p for x in points]
            labels = degrees(d + 1, d)
            y = moments(points, signs, points, p)
            assert matrix_rank(y, labels, p) == len(points) - 2
            if p > 2:
                signs[0] = 2
                y = moments(points, signs, points, p)
                assert matrix_rank(y, labels, p) == len(points) - 1
        print("boundary pairs, d = 1 to 5 over F_" + str(p), "passed")


def check_samples(n, d, p, count, rng):
    slots = degrees(n, 2 * d)
    small, full = degrees(n, d - 1), degrees(n, d)
    for _ in range(count):
        r = rng.randrange(1, 1 << d)
        points = rng.sample(range(1 << n), r)
        weights = [rng.randrange(1, p) for _ in points]
        y = dict(zip(slots, moments(points, weights, slots, p)))
        assert matrix_rank(y, full, p) == matrix_rank(y, small, p) == r
        # Perturb one top moment. Its complementary-subsets minor
        # lives entirely in the remaining block after interpolation.
        s = rng.choice([a for a in slots if a.bit_count() == 2 * d])
        y[s] = (y[s] + 1) % p
        assert matrix_rank(y, full, p) == r + comb(2*d, d)
    print("sampled (n,d,p) =", (n, d, p), "low rank and top perturbations =", count)


def check_constraints():
    # x3 = x1 AND x2. Include an impossible output on demand.
    for p in (2, 3):
        labels = degrees(3, 2)
        counts = Counter()
        for y in product(range(p), repeat=8):
            if any((y[u | 3] - y[u | 4]) % p for u in degrees(3, 1)):
                continue
            r = matrix_rank(y, labels, p)
            if r < 4:
                counts[r] += 1
        assert all(counts[r] == comb(4, r) * (p-1)**r for r in range(4))
        for d in range(2, 6):
            nodes = list(range(1 << d))
            unit = moments(nodes, [1]*len(nodes), nodes, p)
            assert matrix_rank(unit, nodes, p) == 1 << d
            assert matrix_rank(unit, degrees(d, d-1), p) < 1 << d
            points = list(range(1 << (d-1)))
            signs = [(-1)**s.bit_count() for s in points]
            bad = moments(points, signs, points, p)
            assert all(bad[s] == 0 for s in degrees(d-1, d-2))
            assert matrix_rank(bad, points, p) == len(points)
        print("AND gate and two sharpness tests passed over F_" + str(p))


def check_ternary():
    # Product of three ternary sets over F_2. The moment order is one.
    # Monomials are words with at most two nonzero indicator indices.
    labels = [w for w in product(range(3), repeat=3) if w.count(0) >= 2]
    slots = [w for w in product(range(3), repeat=3) if w.count(0) >= 1]
    def index(a, b):
        if any(x and y and x != y for x, y in zip(a, b)):
            return len(slots)
        return slots.index(tuple(max(x,y) for x,y in zip(a,b)))
    table = [[index(a, b) for b in labels] for a in labels]
    atoms = {sum(int(all(not i or x == i for x, i in zip(point, w))) << j
                 for j, w in enumerate(slots)) for point in product((1,2,3), repeat=3)}
    assert len(atoms) == 27
    for value in range(1, 1 << len(slots)):
        # Rank one for a nonzero binary matrix is equivalent to all
        # nonzero rows being identical.
        first = None
        for row in table:
            r = sum(((value >> i) & 1) << j for j, i in enumerate(row))
            if r:
                if first is not None and r != first:
                    break
                first = r
        else:
            atoms.remove(value)
    assert not atoms
    print("ternary alphabet, n = 3, order = 1 over F_2,", 1 << len(slots), "moments passed")



def exact_rank(rows):
    """Rational rank, using only operations over the integers."""
    basis = {}
    for row in rows:
        v = list(row)
        while any(v):
            j = next(j for j, x in enumerate(v) if x)
            if j not in basis:
                basis[j] = v
                break
            u = basis[j]
            v = [u[j]*x-v[j]*y for x,y in zip(v,u)]
            g = gcd(*v)
            if g > 1:
                v = [x//g for x in v]
    return len(basis)


def psd_rank(matrix):
    """Check positivity and rank by exact Schur complements."""
    r = 0
    while matrix:
        col = matrix[0]
        assert col == [row[0] for row in matrix]
        if col[0] == 0:
            assert not any(col)
            matrix = [row[1:] for row in matrix[1:]]
            continue
        assert col[0] > 0
        r += 1
        matrix = [[col[0]*x-row[0]*y for x,y in zip(row[1:],col[1:])]
                  for row in matrix[1:]]
        common = gcd(*(x for row in matrix for x in row))
        if common > 1:
            matrix = [[x//common for x in row] for row in matrix]
    return r


def exact_pairing(weights, labels):
    y = [sum(w for a,w in enumerate(weights) if a & t == t)
         for t in range(len(weights))]
    return [[y[s | t] for s in labels] for t in labels]


def check_real():
    # A (d+1)-cube in a (d+2)-cube. Scale the signed weights by s-1.
    for d in range(1,5):
        s, n = 2 << d, d + 2
        weights = [-1] + [s-1]*(s-1) + [0]*s
        labels = degrees(n,d)
        values = {t: [int(x & t == t) for x in range(2*s)] for t in labels}
        assert psd_rank(exact_pairing(weights, labels)) == s-2
        # The face of the PSD moment cone containing this point has
        # only one possible direction: impose every kernel equation.
        u = [-(s-1)] + [(-1)**x.bit_count() for x in range(1,s)]
        W = [u*2] + [values[t] for t in labels if t & s]
        assert len(W) + s-2 == len(labels)
        assert exact_rank(W) == len(W)
        assert exact_rank(list(values.values())+W) == len(labels)
        prod = [[x*y for x,y in zip(f,g)] for g in values.values() for f in W]
        assert not any(sum(x*y for x,y in zip(weights,f)) for f in prod)
        assert exact_rank(prod) == len(degrees(n,2*d))-1
        # The d-cube with all corner inequalities. Scale by 2^d.
        for a in range(1 << d):
            local = [(1 << d)*(x^a).bit_count()-1 for x in range(1 << d)]
            assert local[a] < 0 and min(x for i,x in enumerate(local) if i != a) > 0
            psd_rank(exact_pairing(local, degrees(d,d-1)))
        print("exact PSD rank, extreme ray and cropped-cube tests at d =", d, "passed")


def check_products():
    # Enumerate all subspaces of V_2 on the 3-cube over F_2 by
    # reduced row echelon forms. A pointwise product is bitwise AND.
    labels = degrees(3,2)
    m = len(labels)
    truth = [sum(1 << x for x in range(8) if x & t == t) for t in labels]
    count = exceptions = 0
    for h in range(m+1):
        for pivots in combinations(range(m),h):
            slots = [(i,j) for i,k in enumerate(pivots)
                     for j in range(k+1,m) if j not in pivots]
            for bits in range(1 << len(slots)):
                W = [truth[k] for k in pivots]
                for b,(i,j) in enumerate(slots):
                    if bits >> b & 1:
                        W[i] ^= truth[j]
                nz = 0
                for w in W:
                    nz |= w
                image = rank((w & t for w in W for t in truth),2)
                if image != nz.bit_count():
                    assert m-h > 5
                    exceptions += 1
                count += 1
    assert exceptions
    print(count, "binary relation spaces on the 3-cube, exceptions at high codimension =", exceptions)


def check_supports():
    for d in (2,3):
        count = cubes = 0
        for r in range(1 << d, (2 << d) - 2):
            for A in combinations(range(16),r):
                count += 1
                k = r-exact_rank(([int(x & t == t) for x in A]
                                  for t in degrees(4,d-1)))
                assert 0 <= k <= d-1 and r >= (2 << d) - (2 << d >> k)
                if r == 1 << d and k:
                    cubes += 1
                    cols = [tuple(x >> i & 1 for x in A) for i in range(4)]
                    kinds = {min(c,tuple(1-x for x in c)) for c in cols if min(c) != max(c)}
                    assert len(kinds) == d
        print(count, "supports on the 4-cube at d =", d,
              "with", cubes, "dependent supports of minimum size")


def check_rectangular(n,e,d,p):
    slots = degrees(n,e+d)
    lo, hi = degrees(n,e), degrees(n,d)
    limit = (2 << e)-2
    expected = set()
    for r in range(limit+1):
        for A in combinations(range(1 << n),r):
            for w in product(range(1,p),repeat=r):
                expected.add((r,moments(A,w,slots,p)))
    total = len(expected)
    assert total == sum(comb(1 << n,r)*(p-1)**r for r in range(limit+1))
    for values in product(range(p),repeat=len(slots)):
        y = dict(zip(slots,values))
        if p == 2:
            r = rank((sum(y[a | b] << i for i,b in enumerate(hi)) for a in lo),p)
        else:
            r = rank(([y[a | b] for b in hi] for a in lo),p)
        if r <= limit:
            expected.remove((r,values))
    assert not expected
    print("rectangular (n,e,d,p) =", (n,e,d,p), "tables =", p**len(slots),
          "low ranks =", total)


if __name__ == "__main__":
    for parameters in [(4, 2, 2), (4, 1, 3), (3, 2, 3), (3, 1, 5)]:
        check_exhaustive(*parameters)
    for parameters in [(4, 2, 2), (4, 1, 2), (3, 2, 3), (3, 1, 3)]:
        check_exhaustive(*parameters, regular=True)
    check_boundary()
    rng = Random(160007)
    for p in (2, 3, 5):
        check_samples(7, 3, p, 40, rng)
    check_constraints()
    check_ternary()
    check_products()
    check_real()
    check_supports()
    for parameters in [(3,1,2,3), (4,1,2,2), (4,1,4,2), (4,2,3,2), (4,2,4,2)]:
        check_rectangular(*parameters)
