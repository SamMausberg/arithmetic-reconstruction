"""Finite checks for Section 25 of Finite witnesses and limiting rank. Python 3, standard library only.

Runs rank calculations on endomorphisms, enumerates small line products over
prime fields, and validates ordinary binary powers over extensions of F_2.
Run with python3 verify.py. No external files or network access are needed.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations
from math import factorial, gcd, prod
from random import Random


def echelon(vectors):
    """Bit-packed row reduction over F_2."""
    rows = {}
    for v in vectors:
        while v:
            j = v.bit_length() - 1
            if j not in rows:
                rows[j] = v
                break
            v ^= rows[j]
    return rows


def nullspace(rows, n):
    pivots = echelon(rows)
    order = sorted(pivots)
    for j in range(n):
        if j in pivots:
            continue
        v = 1 << j
        for i in order:
            if (v & pivots[i]).bit_count() & 1:
                v |= 1 << i
        yield v


def unit(n):
    return [1 << i for i in range(n)]


def outer(u, v, n):
    """Bit-packed u tensor v, v lives in dimension n."""
    w = 0
    while u:
        i = u.bit_length() - 1
        w |= v << (n * i)
        u ^= 1 << i
    return w


def tensor_product(factors):
    n, members = 1, [[1] for _ in factors[0][1]]
    for d, subs in factors:
        members = [[outer(a, b, d) for a in A for b in B]
                   for A, B in zip(members, subs)]
        n *= d
    return n, members


def check_end(factors):
    """Test theorem 1, theorem 3 and (1) in one calculation.

    Write J for the sum in End(X) of subspaces of maps killing member i.
    If X has no full-support indecomposable then End(X)/J is zero.
    If all full-support summands are copies of the circuit, say c copies,
    End(X)/J has dimension c^2. Indeed End(circuit)=k, and every other
    block has an input or output summand missing some label.
    """
    n, members = tensor_product(factors)
    m = len(members)
    constraints = [outer(f, a, n) for U in members
                   for f in nullspace(U, n) for a in U]
    end_dim = n * n - len(echelon(constraints))
    ideal_dim = len(echelon(T for U in members for T in nullspace(
        constraints + [outer(e, a, n) for e in unit(n) for a in U], n * n)))
    c = sum((-1) ** (m + 1 + mask.bit_count()) *
            len(echelon(a for i, U in enumerate(members)
                        if (mask >> i) & 1 for a in U))
            for mask in range(1 << m))
    assert c >= 0 and end_dim - ideal_dim == c * c
    if len(factors) >= m - 1:
        assert c == 0 and end_dim == ideal_dim
    return c


def example(m):
    d = m - 1
    return d, [list(nullspace([f], d)) for f in unit(d) + [(1 << d) - 1]]


def arrangement(rng, m, d):
    while True:
        spaces = [list(echelon(rng.randrange(1, 1 << d)
                               for _ in range(rng.randint(1, d + 1))).values())
                  for _ in range(m)]
        if len(echelon(f for U in spaces for f in nullspace(U, d))) == d:
            return d, spaces


def end_tests():
    rng = Random(145857)
    for m in (3, 4, 5):
        assert check_end([example(m)] * (m - 2)) == 1
        for order in (m - 2, m - 1):
            counts = Counter()
            for _ in range(30):
                factors = [arrangement(rng, m, rng.randint(2, 7 - m))
                           for _ in range(order)]
                counts[check_end(factors)] += 1
            print("End quotient over F_2, m =", m, "factors =", order,
                  "multiplicity histogram", dict(sorted(counts.items())))
    # Two copies of the three-line circuit, testing multiplicity > 1.
    assert check_end([(4, [[1, 4], [2, 8], [3, 12]])]) == 2
    print("Sharp hyperplane examples m = 3,4,5 and doubled circuit verified")


def circuit(vectors, q, binary=False):
    """Find the first dependence along with its support by elimination."""
    def multiply(a, b):
        if binary:
            return table[a][b]
        return (a * b) % q

    def subtract(a, b):
        return (a ^ b) if binary else (a - b) % q

    pivots = {}
    for i, vector in enumerate(vectors):
        row = list(vector) + [int(i == j) for j in range(len(vectors))]
        for j in range(len(vector)):
            if not row[j]:
                continue
            if j in pivots:
                x = row[j]
                row = [subtract(a, multiply(x, b))
                       for a, b in zip(row, pivots[j])]
            else:
                inv = next(a for a in range(1, q) if multiply(a, row[j]) == 1)
                pivots[j] = [multiply(inv, b) for b in row]
                break
        else:
            return i + 1 == len(vectors) and all(row[len(vector):])
    return False


def colorings(m, q):
    """Projective equivalence representatives with >=3 different lines."""
    def visit(prefix, used):
        if len(prefix) == m:
            if used >= 3:
                for rest in permutations(range(3, q + 1), used - 3):
                    mapping = (0, 1, 2) + rest
                    yield tuple(mapping[a] for a in prefix)
            return
        for v in range(min(q + 1, used + 1)):
            yield from visit(prefix + (v,), max(used, v + 1))
    yield from visit((), 0)


def prime_product(columns, q):
    vectors = [[1] for _ in columns[0]]
    for column in columns:
        for i, v in enumerate(column):
            p = (0, 1) if v == 0 else (1, v - 1)
            vectors[i] = [(a * b) % q for a in vectors[i] for b in p]
    return vectors


def compositions(n):
    if not n:
        yield ()
    for i in range(1, n + 1):
        for tail in compositions(n - i):
            yield (i,) + tail


def tree_count(m, q):
    """Prüfer count with temporarily labelled internal vertices."""
    total = Fraction(0)
    for degrees in compositions(m - 2):  # each degree is shifted down by 2
        r = len(degrees)
        assignments = prod(q + 1 - x for a in degrees for x in range(3, a + 2))
        total += Fraction(assignments * factorial(m + r - 2),
                          factorial(r) * prod(factorial(a + 1) for a in degrees))
    assert total.denominator == 1
    return int(total)


def line_tests():
    for q in (2, 3, 5):
        for m in (3, 4, 5):
            configs = list(colorings(m, q))
            count = sum(circuit(prime_product(columns, q), q)
                        for columns in combinations_with_replacement(configs, m - 2))
            assert count == tree_count(m, q), (q, m, count)
            print("Labelled extremal line products over F_%d, m = %d: %d"
                  % (q, m, count))


def field_table(q):
    modulus = {2: 0b11, 4: 0b111, 8: 0b1011, 16: 0b10011}[q]
    def times(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x & q:
                x ^= modulus
            y >>= 1
        return z
    return [[times(x, y) for y in range(q)] for x in range(q)]


def binary_tests():
    global table
    for q in (2, 4, 8, 16):
        table = field_table(q)
        powers = [[1] for _ in range(q)]
        for x in range(q):
            for _ in range(31):
                powers[x].append(table[x][powers[x][-1]])
        total, good = 0, 0
        for n in range(1, 32):
            occupied = [i for i in range(n.bit_length()) if (n >> i) & 1]
            g = gcd(*(i - occupied[0] for i in occupied))
            exponents = [e for e in range(n + 1) if (e & n) == e]
            for tail in combinations(range(2, q), len(occupied) - 1):
                # Ordinary polynomial coefficients in char 2 by Lucas' theorem.
                vectors = [[powers[x][e] for e in exponents] for x in (0, 1) + tail]
                vectors.append([int(e == n) for e in exponents])  # infinity
                expected = all(powers[x][1 << g] == x for x in tail)
                actual = circuit(vectors, q, binary=True)
                assert actual == expected, (n, q, tail)
                total += 1
                good += actual
        print("Ordinary binary powers over F_%d, n = 1..31: %d circuits / %d normalized sets"
              % (q, good, total))


if __name__ == "__main__":
    end_tests()
    line_tests()
    binary_tests()
