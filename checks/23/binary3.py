"""Exact finite checks on the binary three-by-three classification.

Run python3 binary3check.py. No packages are needed. Entries are numbered
in row order, the low bit being position 11. Matrix 94 is P, matrix 238 Q.
All symbolic field arguments are proved in the text.
"""

from collections import Counter
from itertools import combinations, permutations, product

INDEX = range(3)
BITS = range(9)
N = range(512)
PAIRS = tuple(combinations(BITS, 2))
P, Q = 94, 238


def bit(i, j):
    return 1 << (3 * i + j)


def mask(*names):
    """Cofactor labels, with both row and column numbering from 1."""
    return sum(bit(s // 10 - 1, s % 10 - 1) for s in names)


def cofactors(a):
    out = 0
    for i, j in product(INDEX, repeat=2):
        x, y, z, w = [int(bool(a & bit(k, l))) for k, l in product(INDEX, repeat=2)
                      if k != i and l != j]
        out |= (x * w ^ y * z) * bit(i, j)
    return out


C = [cofactors(a) for a in N]


def rank(a):
    x = C[a]
    # Euler's identity for a cubic determinant in characteristic two.
    return 3 if (a & x).bit_count() % 2 else 2 if x else int(a != 0)


def covercost(a):
    rows = [(a >> (3*i)) & 7 for i in INDEX]
    return min(sum(min(x.bit_count(), (x ^ u).bit_count()) for x in rows)
               for u in range(1, 8))


def orbit(a):
    return {sum(bit(i, j) for i, j in product(INDEX, repeat=2)
                if a & (bit(cols[j], rows[i]) if transpose else bit(rows[i], cols[j])))
            for transpose in (False, True) for rows in permutations(INDEX)
            for cols in permutations(INDEX)}


def value(h, a):
    return (h & C[a]).bit_count() & 1


def outputs(tests, matrix):
    return sum(value(h, matrix) << i for i, h in enumerate(tests))


def jets(tests, a):
    const = outputs(tests, a)
    lin = [const ^ outputs(tests, a ^ (1 << i)) for i in BITS]
    quad = {(i, j): const ^ lin[i] ^ lin[j] ^ outputs(tests, a ^ (1 << i) ^ (1 << j))
            for i, j in PAIRS}
    return const, lin, quad


def census():
    thin = [a for a in N if rank(a) <= 1]
    costs = []
    for a in N:
        cost = covercost(a)
        assert cost == min((x ^ a).bit_count() for x in thin)
        costs.append(cost)
    assert Counter(costs) == {0: 50, 1: 198, 2: 222, 3: 42}
    assert {a for a in N if costs[a] == 3} == orbit(P) | orbit(Q)
    reps = {
        29: (mask(31), mask(32, 33)),
        78: (mask(22), mask(23, 32)),
        79: (mask(22), mask(33)),
        119: (mask(12), mask(13, 32)),
        Q: (mask(11), mask(12, 13)),
    }
    assert {a for a in N if costs[a] > 1 and rank(a) == 2} == set().union(*map(orbit, reps))
    for a, tests in reps.items():
        c, lin, _ = jets(tests, a)
        assert c and c not in lin
    for a in N:
        if costs[a] > 1:
            # All 512 single combinations over the binary field.
            passed = [h for h in N if value(h, a) and all(value(h, a ^ (1 << i)) for i in BITS)]
            assert passed == ([a] if rank(a) == 3 else [])
    print("Exact costs for all 512 matrices", Counter(costs))
    print("One edit verified on all eligible matrices; rank-two representatives", list(reps))


def triples():
    for a, tests, expected in [
        (P, (mask(13), mask(21, 22, 31), mask(33)), {(3, 7): [(1, 0, 1)]}),
        (Q, (mask(11), mask(12, 21), mask(13, 22, 31)),
         {(2, 7): [(0, 1, 1)], (5, 6): [(1, 0, 1)]})]:
        c, lin, quad = jets(tests, a)
        solutions = {}
        for i, j in PAIRS:
            found = [(x, y, z) for x, y, z in product(range(2), repeat=3)
                     if c == (x*lin[i] ^ y*lin[j] ^ z*quad[i, j])]
            if found:
                solutions[i, j] = found
                assert all(z != x*y for x, y, z in found)
        assert solutions == expected
        print("Three tests, matrix", a, "exceptional linearized pairs (zero-based)", solutions)


def table(poly):
    q = 1 << (poly.bit_length()-1)

    def mul(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x & q:
                x ^= poly
            y >>= 1
        return z
    result = [[mul(i, j) for j in range(q)] for i in range(q)]
    assert all(len(set(row)) == q for row in result[1:])
    return result


def finite_pairs():
    for a in (P, Q):
        for mod in (0b11, 0b111):
            field = table(mod)
            q = len(field)
            # For each test, collect its zeros in the entire two-edit ball.
            zeros = []
            for h in N:
                c, lin, quad = jets((h,), a)
                z = 0
                for i, j in PAIRS:
                    for x, y in product(range(q), repeat=2):
                        v = c ^ (lin[i]*x) ^ (lin[j]*y) ^ (quad[i, j]*field[x][y])
                        z = (z << 1) | int(v == 0)
                zeros.append(z)
            count = sum(not (zeros[i] & zeros[j]) for i, j in combinations(N, 2))
            assert bool(count) == (a == P and q == 2)
            print("Matrix", a, "field size", q, "certifying unordered binary pairs", count)


def examples():
    f, lf, qf = jets((P,), P)
    assert f == 1 and not any(lf)
    for mod in (0b11, 0b111, 0b1011, 0b10011, 0b100101):
        field = table(mod)
        q = len(field)
        image = {field[x][x] ^ x for x in range(q)}
        assert len(image) == q // 2
        g0, l0, q0 = jets((mask(13, 23),), P)
        g1, l1, q1 = jets((mask(23, 33),), P)
        assert not g0 and not g1
        for t in range(q):
            lv = [x ^ (t*y) for x, y in zip(l0, l1)]
            assert lv == [t, 1, 0]*3
            success = True
            for i, j in PAIRS:
                if qf[i, j]:
                    for x in range(1, q):
                        y = field[x].index(1)
                        if not (field[x][lv[i]] ^ field[y][lv[j]] ^ q0[i, j] ^ (t*q1[i, j])):
                            success = False
            assert success == (t not in image)
        print("All Artin-Schreier parameters checked in order", q)
    # In F_2[t], linear polynomials are recorded by their two coefficient bits.
    g0, l0, q0 = jets((mask(32, 33),), P)
    g1, l1, q1 = jets((mask(23, 33),), P)
    assert not g0 and not g1
    lv = [a ^ (2*b) for a, b in zip(l0, l1)]
    assert lv == [3, 1, 1, 2, 0, 0, 2, 0, 0]
    exceptional = []
    for i, j in PAIRS:
        if qf[i, j]:
            assert not q0[i, j] and not q1[i, j]
            assert lv[i] or lv[j]
            if lv[i] and lv[j]:
                exceptional.append((i, j))
    assert exceptional == [(2, 6)]
    print("Nonsquare construction, exceptional pair 13 and 31")


def identities():
    for h in (1 << i for i in BITS):
        c, b, _ = jets((h,), Q)
        assert c == 1
        assert [b[3*i+j] ^ b[3*i+2] ^ b[6+j] ^ b[8] for i, j in product(range(2), repeat=2)] == [0,1,1,0]
        c, b, _ = jets((h,), P)
        for i, j in product(INDEX, repeat=2):
            correction = sum(b[3*x+y] for x, y in product(INDEX, repeat=2)
                             if (P & bit(i, y)) and (P & bit(x, j)))
            assert (c * bool(P & bit(i, j)) + correction) % 2 == bool(h & bit(i, j))
    print("Derivative identities checked on all nine basis cofactors")


if __name__ == "__main__":
    census()
    triples()
    finite_pairs()
    examples()
    identities()
