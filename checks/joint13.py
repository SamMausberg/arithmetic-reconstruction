"""Small exact checks for the joint-answer theorems. Python 3.10+, standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def span(rows):
    points = {0}
    for r in rows:
        if r not in points:
            points.update([x ^ r for x in points])
    return points


def affine_gate_test(d):
    """All truth tables on a d-space. Work modulo periods without a basis choice."""
    V = range(1 << d)
    shifts = [[x ^ u for x in V] for u in V]
    nonaffine = rigid = 0
    for table in range(1 << len(V)):
        g = [(table >> i) & 1 for i in V]
        D = [sum((g[x] ^ g[z]) << x for x, z in enumerate(row)) for row in shifts]
        P = {x for x in V if not D[x]}
        # A restriction to one direction is literal on the quotient by P.
        minimal = []
        for a in V:
            da = D[a]
            if not da:
                continue
            if any(db and db != da and db & da == db for db in D):
                continue
            minimal.append(a)
            remaining = {b for b in V if D[b] & ~da == 0}
            assert remaining == P | {a ^ u for u in P}
        assert len(span(P | set(minimal))) == len(V)
        for a in V:
            for b in V:
                if D[b] and D[b] != D[a] and D[b] & D[a] == D[b]:
                    assert D[a ^ b] == D[a] ^ D[b]
        isaff = all(g[x] == (g[0] ^ (sum(g[1 << j] ^ g[0] for j in range(d)
                                         if (x >> j) & 1) & 1)) for x in V)
        plane = next(((a, b, x) for a in minimal for b in minimal for x in V
                      if g[x] ^ g[x ^ a] ^ g[x ^ b] ^ g[x ^ a ^ b]), None)
        assert (plane is None) == isaff
        if plane:
            nonaffine += 1
            rigid += len(P) == 1
            a, b, x = plane
            # Translate so that each of the four pairs can be singled out.
            patterns = {tuple(g[x ^ delta ^ t] for t in (0, a, b, a ^ b))
                        for delta in (0, a, b, a ^ b)}
            assert len(patterns) == 4
            assert all(sum(p) in (1, 3) for p in patterns)
    assert nonaffine == (1 << len(V)) - (1 << (d + 1))
    print(f"Arity {d}: {1<<len(V)} tables, {nonaffine} nonaffine, {rigid} nonaffine without periods.")


def moments(c, p):
    a = list(c)
    for i in range((len(c)-1).bit_length()):
        for j in range(len(c)):
            if not j & (1 << i):
                a[j] = (a[j] + a[j | (1 << i)]) % p
    return a


def costs(n, p):
    k = 1 << n
    obs = [D for D in range(1, (1 << k)-1) if all(
        not (D >> i & 1) or D >> j & 1 for i in range(k) for j in range(k)
        if i & j == j)]
    costs = {D: k for D in obs}
    for c in product(range(p), repeat=k-1):
        w = moments(c + (0,), p)
        if w[0] != 1:
            continue
        mask = sum((a == 1) << j for j, a in enumerate(w))
        for D in obs:
            if D & mask == D:
                costs[D] = min(costs[D], sum(a != 0 for a in c))
    for D in obs:
        r = min(i.bit_count() for i in range(k) if D >> i & 1 == 0)
        assert costs[D] == (1 << r) - 1
    print(f"All {len(obs)} nonempty proper downsets on {n} switches over F_{p}: sharp support.")


def atoms(vectors, x):
    # Use only the intersection prescription, without assuming it is positive.
    n = len(vectors)
    a = [F(1, x ** (len(span(vectors[i] for i in range(n) if s >> i & 1)).bit_length()-1))
         for s in range(1 << n)]
    for j in range(n):
        for s in range(1 << n):
            if not (s >> j & 1):
                a[s] -= a[s | (1 << j)]
    assert sum(a) == 1
    return a


def incidence():
    for d in range(1, 5):
        cols = list(range(1, 1 << d))
        for x in (2, 3, 4, 5, 7, 8, 9, 16):
            a = atoms(cols, x)
            assert a[0] == prod(1 - F(1 << j, x) for j in range(d))
            assert (min(a) >= 0) == (x & (x-1) == 0 or x >= (1 << (d-1)))
    print("32 projective tables through binary rank four: avoidance and full positivity sets agree.")
    # For the triangle, 2-colouring is impossible. Two reports give 24 proper colourings.
    for b in range(1, 4):
        q = 1 << b
        target = atoms([3, 5, 6], q)
        words = Counter(sum((c[i] == c[j]) << l for l, (i, j) in enumerate(combinations(range(3), 2)))
                        for c in product(range(q), repeat=3))
        assert [F(words[i], q**3) for i in range(8)] == target
        assert target[0] == F(q*(q-1)*(q-2), q**3)
    print("The triangle has nonmark probabilities 0, 3/8 and 21/32.")


def probability_cost():
    checks = 0
    for n in range(2, 7):
        for d in range(1, n):
            for m in range(1, n+1):
                # Replacing any pattern by a single omission weakly improves every reading.
                best = min(sum(sorted(Counter(c).values(), reverse=True)[:d])
                           for c in product(range(n), repeat=m))
                assert best == min(d, m)
                checks += 1
    print(f"{checks} positive cost optima for dimensions up to six.")


def logic():
    for b, c, z in product((0, 1), repeat=3):
        assert (z == b*c) == ((b, c ^ z) != (1, 1) and (b, z) != (0, 1))
    for d in range(1, 5):
        affine_gate_test(d)
    # Calibrating the basis for all period-free, nonaffine colourings of the plane.
    for g in product(range(2), repeat=4):
        if sum(g) % 2 == 0:
            continue
        maps = [[0, a, b, a ^ b] for a, b in product(range(4), repeat=2)]
        good = [T for T in maps if [g[u] for u in T] == list(g)]
        assert len(good) == (6 if g[0] != g[1] == g[2] == g[3] else 2)
        assert all(len(set(T)) == 4 for T in good)
    print("Homogeneous calibration and gate truth table verified.")


if __name__ == "__main__":
    for p in (2, 3, 5):
        costs(3, p)
    probability_cost()
    incidence()
    logic()
