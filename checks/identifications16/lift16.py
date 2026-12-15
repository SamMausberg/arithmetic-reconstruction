"""Finite checks for Indexing a table with dependent entries.

Use Python 3.10 or later, without -O. All comparisons are exact.
Only the standard library is used.
"""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def parts(values):
    for i in range(len(values) + 1):
        yield from combinations(values, i)


def accepted(test, word):
    return all(word[i] in allowed for i, allowed in test)


def probability(test, pi, r):
    return prod(r * sum(pi[i][v] for v in allowed) for i, allowed in test)


def normalized(tests, word, pi, r):
    return sum((mass / probability(m, pi, r) for m, mass in tests
                if accepted(m, word)), F(0))


def factor_space(pi, r):
    alphabet = [-1] + list(range(len(pi[0])))
    for word in product(alphabet, repeat=len(pi)):
        mass = prod(1 - r if v == -1 else r * pi[i][v] for i, v in enumerate(word))
        if mass:
            yield word, mass


def bases(n, degree):
    return [j for j in product(range(3), repeat=n) if sum(map(bool, j)) <= degree]


# Off the first basis vector, the value at -1, representing a blank, is zero.
basis = ((1, 1, 1, 1), (1, -1, 0, 0), (1, 1, -2, 0))
norms = (F(1), F(2, 3), F(2))


def phi(j, word):
    return prod(basis[v][word[i]] for i, v in enumerate(j))


def erasure():
    # The sum of the five coordinates vanishes in F_3. Any four are independent.
    n, ell, w, R = 5, 2, 2, 3
    pi = [(F(1, 3),) * 3] * n
    q, r = F(2, 3), F(1, 4)
    p = r * q
    eta = r * (1 + 1 / (p * R))
    assert eta == F(3, 4)
    Y = [y for y in product(range(3), repeat=n) if sum(y) % 3 == 0]
    Z = list(factor_space(pi, r))
    tests = [(((i, (1, 2)),), F(1, 10)) for i in range(n)]
    for i, j in combinations(range(n), 2):
        allowed = (0, 2) if i % 2 else (0, 1)
        tests.append((((i, (1, 2)), (j, allowed)), F(1, 20)))
    supports = [frozenset(i for i, _ in test) for test, _ in tests]
    for U in parts(range(n)):
        load = sum(m for (_, m), S in zip(tests, supports) if set(U) <= S)
        assert load <= F(1, R) ** len(U)
    wy = {y: normalized(tests, y, pi, F(1)) for y in Y}
    wz = {z: normalized(tests, z, pi, r) for z, _ in Z}
    assert sum(wy.values()) == len(Y)
    assert sum(m * wz[z] for z, m in Z) == 1
    J = bases(n, ell)
    A = {j: frozenset(i for i, v in enumerate(j) if v) for j in J}
    N = {j: prod(norms[v] for v in j) for j in J}
    values = {y: [phi(j, y) for j in J] for y in Y}
    zvalues = {z: [phi(j, z) for j in J] for z, _ in Z}
    thresholds = sorted(set(wy.values()) | {F(0)})
    restrictions = 0
    for b in thresholds:
        T = [y for y in Y if wy[y] <= b]
        alpha = F(len(T), len(Y))
        c = {j: F(sum(values[y][a] for y in T), len(Y)) / N[j]
             for a, j in enumerate(J)}
        cs = list(c.values())
        assert sum(c[j] ** 2 * N[j] for j in J) <= alpha
        G = {z: sum(a * v for a, v in zip(cs, zvalues[z]) if v) for z, _ in Z}
        assert sum(m * G[z] for z, m in Z) == alpha
        assert sum(m * G[z] ** 2 for z, m in Z) <= alpha
        actual = sum(m * G[z] ** 2 * wz[z] for z, m in Z)
        whole = F(0)
        for (test, mass), S in zip(tests, supports):
            low = high = F(0)
            for digits in product(*(allowed for _, allowed in test)):
                v = [-1] * n
                for (i, _), digit in zip(test, digits):
                    v[i] = digit
                same = [y for y in T if all(y[i] == v[i] for i in S)]
                sub = {}
                for j in J:
                    key = tuple(0 if i in S else t for i, t in enumerate(j))
                    inside = prod(basis[j[i]][v[i]] for i in S)
                    sub[key] = sub.get(key, F(0)) + inside * c[j]
                for key, d in sub.items():
                    d2 = d ** 2 * N[key] * r ** len(A[key])
                    if len(A[key]) <= ell - w:
                        exact = F(sum(phi(key, y) for y in same) * 3 ** len(S),
                                  len(Y)) / N[key]
                        assert d == exact
                        low += d2 / 2 ** len(S)
                        restrictions += 1
                    else:
                        high += d2 / 2 ** len(S)
            assert low <= F(sum(accepted(test, y) for y in T), len(Y)) / (q ** len(S))
            assert high <= 2 ** w * sum(c[j] ** 2 * N[j] * r ** len(A[j]) *
                                         p ** (-len(A[j] & S)) for j in J)
            whole += mass * (low + high)
        assert whole == actual
        assert actual <= alpha * (b + 2 ** w * eta ** (ell - w + 1))
    print(f"Erasure: {len(Y)} dependent words, {len(Z)} product outcomes, "
          f"{len(thresholds)} thresholds and {restrictions} low coefficient identities.")


def colours():
    pi = [(F(1, 2), F(1, 3), F(1, 6)),
          (F(1, 3), F(1, 2), F(1, 6)),
          (F(1, 4), F(1, 4), F(1, 2))]
    tests = [(((0, (0, 1)),), F(1, 5)),
             (((1, (1,)),), F(1, 5)),
             (((2, (0, 2)),), F(1, 5)),
             (((0, (2,)), (1, (0, 2))), F(1, 5)),
             (((0, (1,)), (2, (1,))), F(1, 5))]
    r, q = F(1, 4), F(1, 6)
    p = r * q
    aligned = [(tuple((i, (1,)) for i, _ in t), m) for t, m in tests]
    product_pi = [(1 - p, p)] * len(pi)
    W = [(normalized(tests, z, pi, r), m) for z, m in factor_space(pi, r)]
    U = [(normalized(aligned, z, product_pi, F(1)), m)
         for z, m in factor_space(product_pi, F(1))]
    assert sum(m * v for v, m in W) == sum(m * v for v, m in U) == 1
    breaks = {v for v, _ in W + U}
    for a in breaks:
        assert sum(m * max(0, a - v) for v, m in W) <= sum(
            m * max(0, a - v) for v, m in U)
    print(f"Alignment: checked all {len(breaks)} breakpoints of the convex comparison.")

    # h=2, four colours. The disjoint pair law has its unrenormalized mass.
    lam = [(left + right, u * v) for left, u in tests for right, v in tests
           if not ({i for i, _ in left} & {i for i, _ in right})]
    assert 0 < sum(m for _, m in lam) < 1
    J = list(combinations(range(4), 2))
    rows = []
    for z, Pz in factor_space(pi, r):
        active = [i for i, t in enumerate(z) if t >= 0]
        mean = F(0)
        for a in product(range(4), repeat=len(active)):
            assignment = dict(zip(active, a))
            vs = [normalized(tests, [t if assignment.get(i) == j else -1
                                      for i, t in enumerate(z)], pi, r / 4)
                  for j in range(4)]
            mean += sum(vs[i] * vs[j] for i, j in J) / (len(J) * 4 ** len(active))
            rows.append((vs, Pz / 4 ** len(active)))
        assert mean == normalized(lam, z, pi, r)
    assert sum(m for _, m in rows) == 1
    # All nontrivial simultaneous lower-tail thresholds, including ties.
    levels = sorted({v for vs, _ in rows for v in vs})
    count = 0
    for a in levels:
        one = [sum(m for vs, m in rows if vs[i] <= a) for i in range(4)]
        for S in parts(range(4)):
            if len(S) >= 2:
                joint = sum(m for vs, m in rows if all(vs[i] <= a for i in S))
                assert joint <= prod(one[i] for i in S)
                count += 1
    print(f"Colours: {len(W)} conditional identities, {len(rows)} coloured outcomes "
          f"and {count} simultaneous lower-tail comparisons.")


def flags():
    for k in range(1, 6):
        p = F(1, 2 ** k)
        n = int(2 * (k + 1) / p)
        b = [comb(n, j) * p ** j * (1 - p) ** (n - j) for j in range(n + 1)]
        t = b.copy()
        for j in range(k + 2):
            t[j] -= b[0] * (-1) ** j * comb(k + 1, j)
        assert t[0] == 0 and min(t) == 0 and sum(t) == 1
        for a in range(k + 1):
            for c in range(k + 1 - a):
                # a specified flags, c specified nonflags.
                prob = sum(mass * F(comb(n - a - c, j - a), comb(n, j))
                           for j, mass in enumerate(t) if a <= j <= n - c)
                assert prob == p ** a * (1 - p) ** c
    print("Flags: all prescribed patterns through orders one to five pass.")


def list_example():
    # The real parameters are huge. Here the exponents can be checked as integers.
    for t in range(3, 16):
        n = 2 ** t
        ell = (n - 1) * (n ** 3 + n + t)
        assert 2 * ell <= 2 * n ** 4 - n ** 3
        assert n * (n ** 3 + n) + 3 * n * (ell - n ** 4) < 0
        k = n // 6
        assert 2 * n + 5 * (3 * k - n) < 0
    print("Impossible outputs: both large-alphabet counting estimates pass for 13 sizes.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O to check assertions.")
    erasure()
    colours()
    flags()
    list_example()
