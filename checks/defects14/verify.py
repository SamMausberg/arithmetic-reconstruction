"""Finite checks for Smith weights and Fourier duality. Python 3.10+, no packages.

Run from the archive root with python3 checks/defects14/verify.py.
Failures raise AssertionError. Only the small ranges printed below are tested.
"""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement as lists, permutations, product
from operator import xor
from functools import reduce


# Elements use the polynomial basis, with moduli X, X^2+X+1 and X^3+X+1.
# The additive character uses the absolute field trace. Store a matrix as a
# sequence of packed columns.
def finite_field(q, n):
    modulus = {2: 0b10, 4: 0b111, 8: 0b1011}[q]
    width = q.bit_length() - 1
    size = q ** n
    vectors = range(size)
    field = range(q)

    def mul(x, y):
        t = 0
        while y:
            if y & 1:
                t ^= x
            y >>= 1
            x <<= 1
            if x & q:
                x ^= modulus
        return t

    def trace(a):
        t = 0
        for _ in range(width):
            t ^= a
            a = mul(a, a)
        assert t in (0, 1)
        return t

    def digit(x, i):
        return (x >> (width * i)) & (q - 1)

    def pack(xs):
        return sum(x << (width * i) for i, x in enumerate(xs))

    def transpose_character(u):
        # The bit paired with position (i,j) in T is determined by
        # Tr_{q/2}(T_{ij} * sigma(U_{ji})).
        out = 0
        for j, i in product(range(n), repeat=2):
            x = digit(u, i * n + j)
            y = mul(x, x)
            for b in range(width):
                out |= trace(mul(1 << b, y)) << (width * (j * n + i) + b)
        return out

    scales = [[pack(mul(a, digit(x, i)) for i in range(n))
               for x in vectors] for a in field]
    phi = [pack(mul(digit(x, i), digit(x, i)) for i in range(n))
           for x in vectors]
    phi_inv = [0] * size
    for x, y in enumerate(phi):
        phi_inv[y] = x
    assert (phi_inv == phi) == (q in (2, 4))
    forward, backward = [], []
    bases = []
    for matrix in range(q ** (n*n)):
        columns = tuple((matrix >> (width*n*i)) & (size - 1) for i in range(n))
        table = [reduce(xor, (scales[digit(x, i)][y]
                              for i, y in enumerate(columns))) for x in vectors]
        if len(set(table)) == size:
            spaces = [frozenset((0,))]
            for y in columns:
                spaces.append(frozenset(x ^ scales[a][y] for x in spaces[-1]
                                        for a in field))
            bases.append((columns, spaces))
        forward.append(tuple(table[x] for x in phi))
        backward.append(tuple(table[x] for x in phi_inv))

    return forward, backward, bases, transpose_character


def hadamard(values):
    out = list(values)
    d = 1
    while d < len(out):
        for start in range(0, len(out), 2*d):
            for j in range(start, start+d):
                a, b = out[j], out[j+d]
                out[j], out[j+d] = a+b, a-b
        d *= 2
    return out


def greedy(d):
    left = list(d)
    lengths = []
    while left:
        y = left.pop(0)
        count = 1
        for x in list(left):
            if 2*y <= x:
                left.remove(x)
                count += 1
                y = x
        lengths.append(count)
    return lengths


def nilpotent_shape(table, q, n):
    spaces = set(range(len(table)))
    ranks = [n]
    logs = {q**k: k for k in range(n+1)}
    for _ in range(n):
        spaces = {table[x] for x in spaces}
        ranks.append(logs[len(spaces)])
    if ranks[-1] != 0:
        return None
    columns = [a-b for a, b in zip(ranks, ranks[1:])]
    return [sum(z >= j for z in columns) for j in range(1, columns[0]+1)]


def count_tables(d, bases, forward, backward):
    """Use two separate tests on each flag, without dualizing either one."""
    e = [2*x-1 for x in d]
    signatures = sorted(set(sum(y <= x for y in d) for x in d))
    flags = {}
    for columns, subspaces in bases:
        key = tuple(subspaces[i] for i in signatures)
        if key not in flags:
            flags[key] = (
                tuple((v, subspaces[sum(y <= 2*x for y in e)])
                      for v, x in zip(columns, e) if 2*x < e[-1]),
                tuple((v, subspaces[sum(2*y <= x for y in d)])
                      for v, x in zip(columns, d)))
    A = [0] * len(forward)
    B = [0] * len(backward)
    for atest, btest in flags.values():
        for m, table in enumerate(forward):
            A[m] += all(table[v] in sub for v, sub in atest)
        for m, table in enumerate(backward):
            B[m] += all(table[v] in sub for v, sub in btest)
    return len(flags), A, B


def check_fourier(q, n, weight_lists):
    forward, backward, bases, pairing = finite_field(q, n)
    transpose = [pairing(i) for i in range(len(backward))]
    assert len(set(transpose)) == len(backward)
    shapes = [nilpotent_shape(table, q, n) for table in backward]
    count = 0
    for d in weight_lists:
        nflags, A, B = count_tables(d, bases, forward, backward)
        if d == (1, 2):
            # e=(1,3) forces an F-invariant line. In dimension two the
            # primary test asks whether F^a has an eigenvalue in F_2.
            a = q.bit_length() - 1

            def degree_one(table):
                for x in range(1, q*q):
                    y = x
                    for _ in range(a):
                        y = table[y]
                    if y == x or y == 0:
                        return True
                return False

            for z, table in zip(A, forward):
                assert (z > 0) == degree_one(table)
            if q == 8:
                # The two smaller fields cannot distinguish the twists.
                _, rev_A, rev_B = count_tables(d, bases, backward, forward)
                changes = [sum(x != y for x, y in zip(u, v))
                           for u, v in ((A, rev_A), (B, rev_B))]
                assert all(changes)
                print("Reversing Frobenius over F_8 at d=(1,2) changes "
                      f"{changes[0]} A counts and {changes[1]} B counts.")
        m = sum(y < 2*x for y in d for x in d)
        gamma = greedy(d)
        fourier = hadamard(A)
        for u, z in enumerate(B):
            assert fourier[transpose[u]] == q**m * z, (q, d, u, z)
            lam = shapes[u]
            predicted = lam is not None and all(
                sum(lam[:i]) <= sum(gamma[:i]) for i in range(1, n+1))
            assert predicted == (z > 0), (q, d, u, lam, z)
        count += 1
        if (q, n, d) == (2, 4, (1, 1, 3, 3)):
            # Companion blocks for x^2+x+1 twice, x^4+x+1, and (x^2+x+1)^2.
            def slot(*cols):
                return sum(x << (4*j) for j, x in enumerate(cols))
            assert nflags == 35
            assert A[slot(2, 3, 8, 12)] == 5
            assert A[slot(2, 4, 8, 3)] == 0
            assert A[slot(2, 4, 8, 5)] == 1
            for u, f in enumerate(backward):
                assert all(f[f[v]] == 0 for v in range(16)) == (B[u] > 0)
            print("Opening example: invariant-plane counts 5, 0 and 1 among 35.")
    print(f"Fourier and nilpotent support, q={q}, n={n}: "
          f"{count} lists x {len(backward)} matrices.")


def check_rectangles(extra, limit):
    """M=(Z/4)^2, optionally extended by (Z/2)^2.

    Let C(u,v)=(-v,u-v), F(x,y)=(Cx+2y,x+Cy) and V=2F^{-1}.
    Omit y and the second summand if extra is false.  Thus the top layer
    has one or two irreducible factors of degree two, and the second
    layer has one. The plus-two case has a non-split top F-module.
    """
    moduli = (4, 4) + (2, 2) * extra
    points = tuple(product(*(range(m) for m in moduli)))
    zero = points[0]
    n = 4 + 2*extra

    @cache
    def add(x, y):
        return tuple((a+b) % m for a, b, m in zip(x, y, moduli))

    def op(x):
        a, b = x[:2]
        c, d = x[2:] if extra else (0, 0)
        return ((-b + 2*c) % 4, (a-b + 2*d) % 4) + (
            ((a-d) % 2, (b+c-d) % 2) if extra else ())

    F = {x: op(x) for x in points}
    V = {F[x]: add(x, x) for x in points}
    assert len(V) == len(points)
    assert all(V[F[x]] == F[V[x]] == add(x, x) for x in points)

    subgroups = {frozenset([zero])}
    stack = list(subgroups)
    while stack:
        H = stack.pop()
        for x in points:
            if x in H:
                continue
            twice = add(x, x)
            larger = frozenset(add(h, g) for h in H
                               for g in (zero, x, twice, add(x, twice)))
            if larger not in subgroups:
                stack.append(larger)
                subgroups.add(larger)
    by_size = [[H for H in subgroups if len(H) == 2**i]
               for i in range(n+1)]

    @cache
    def flag_patterns(sizes):
        # Record every pair of minimal step indices for each possible
        # action of F and V on a flag with the specified dimensions.
        found = set()

        def extend(chain):
            if len(chain) == len(sizes):
                def index(H, f):
                    return next(i for i, R in enumerate(chain)
                                if all(f[z] in R for z in H))
                found.add(tuple((index(H, F), index(H, V)) for H in chain))
                return
            for H in by_size[sizes[len(chain)]]:
                if not chain or chain[-1] < H:
                    extend(chain+[H])
        extend([])
        return found

    def flag_exists(d):
        levels = (0, *sorted(set(d)))
        sizes = tuple(sum(y <= x for y in d) for x in levels)
        return any(all(levels[i] <= 2*x and 2*levels[j] <= x
                       for x, (i, j) in zip(levels, pattern))
                   for pattern in flag_patterns(sizes))

    def valid(a, b, c, d, *row):
        return (a <= b <= 2*a and c <= d <= 2*c and
                2*a <= c and 2*b <= d and
                (not row or row[0] <= row[1] <= 2*row[0]))

    stats = Counter()
    for d in lists(range(1, limit+1), n):
        actual = flag_exists(d)
        predicted = any(valid(*row) for row in permutations(d))
        assert actual == predicted, (moduli, d, actual, predicted)
        stats[actual] += 1
    print(f"Rectangles on {moduli}: {len(subgroups)} subgroups, "
          f"{stats[True]} accepted lists, {stats[False]} rejected lists.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require Python assertions.")
    for n in (1, 2, 3):
        check_fourier(2, n, lists(range(1, 7), n))
    check_fourier(4, 2, lists(range(1, 7), 2))
    check_fourier(8, 2, lists(range(1, 7), 2))
    check_fourier(2, 4, [(1, 1, 3, 3)])
    check_rectangles(False, 12)
    check_rectangles(True, 8)
