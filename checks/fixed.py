"""Fixed-base search in rank two, with prime residue field and groups killed by p.

python3 checks/fixed.py 2 3 0,2 0,2 1,3

The three pairs are the two successive lists and the composite. For diagrams
use solve(p, e, initial, edges), numbering the noninitial vertices from 1.
initial[i-1] prescribes 0 -> i, and edges[i, j] prescribes i -> j.
A witness is a tuple of lattices (initial vertex included) and the four
entries of F in row order. Polynomials have coefficients in increasing order.
Use lattices_only=True to stop before checking the ramification and Frobenius.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, product, zip_longest
from math import isqrt
import sys


def order(x):
    return next((i for i, c in enumerate(x) if c), float('inf'))


def relative(left, right):
    # A lattice (a,b,z) has basis columns (u^a,0), (z,u^b), deg z < a.
    a, b, z = left
    c, d, w = right
    if c < a or d < b:
        return None
    diff = (x - y for x, y in zip_longest(w, (0,) * (d-b) + z, fillvalue=0))
    m = min(c-a, d-b, order(diff)-a)
    if m < 0:
        return None
    return m, c+d-a-b-m


ROOT = (0, 0, ())


@lru_cache(None)
def choices(p, pair):
    low, high = pair
    out = []
    for a in range(low, high + 1):
        for coeffs in product(range(p), repeat=a-low):
            lattice = a, low+high-a, (0,) * low + coeffs
            if relative(ROOT, lattice) == pair:
                out.append(lattice)
    return out


def multiply(x, y):
    if not x or not y:
        return ()
    z = [0] * (len(x) + len(y) - 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[i+j] += a * b
    return tuple(z)


def constraints(p, e, precision, delta, lattices):
    # For det F of order delta, B^-1 F sigma(B) has total exponent
    # delta+(p-1)(a+b). Its smaller exponent must be >= total-e and >= 0.
    def power(i):
        return (0,) * i + (1,)
    for a, b, z in lattices:
        h = a + b
        threshold = h + max(0, delta + (p-1)*h - e)
        adj = ((power(b), tuple(-x for x in z)), ((), power(a)))
        twist = tuple(t for x in z for t in (x,) + (0,) * (p-1))
        columns = ((power(p*a), ()), (twist, power(p*b)))
        for row, col in product(adj, columns):
            # Require adj(B) F sigma(B) to vanish below threshold.
            factors = [multiply(x, y) for x, y in product(row, col)]
            for degree in range(threshold):
                eq = [0] * (4 * precision)
                for k, poly in enumerate(factors):
                    for j, c in enumerate(poly):
                        if 0 <= degree-j < precision:
                            eq[k*precision+degree-j] = c % p
                if any(eq):
                    yield eq


def kernel(rows, width, p):
    pivots = {}
    for row in rows:
        while any(row):
            j = order(row)
            t = row[j]
            if j not in pivots:
                pivots[j] = [x * pow(t, -1, p) % p for x in row]
                break
            row = [(x - t*y) % p for x, y in zip(row, pivots[j])]
    for k in range(width):
        if k not in pivots:
            x = [0] * width
            x[k] = 1
            for j in sorted(pivots, reverse=True):
                x[j] = -sum(a*b for a, b in zip(x, pivots[j])) % p
            yield x


def candidates(basis, p):
    # Each determinant coefficient is quadratic. Values on the basis
    # and pairwise sums detect every nonzero quadratic, also in F_2.
    for i, x in enumerate(basis):
        yield x
        for y in basis[:i]:
            yield [(a+b) % p for a, b in zip(x, y)]


def frobenius(p, e, lattices):
    precision = max(relative(ROOT, lattice)[1] for lattice in lattices) + e + 1
    limit = 2*e - (p-1) * max(a+b for a, b, _ in lattices)
    for delta in range(limit+1):
        rows = constraints(p, e, precision, delta, lattices)
        # Higher terms do not contribute to the determinant through degree delta.
        starts = range(0, 4*precision, precision)
        length = min(precision, delta+1)
        basis = [x for x in kernel(rows, 4*precision, p)
                 if any(any(x[i:i+length]) for i in starts)]
        for x in candidates(basis, p):
            a, b, c, d = (x[i:i+precision] for i in starts)
            # A smaller determinant order only weakens the required bounds.
            for h in range(delta+1):
                indices = range(max(0, h+1-precision), min(h+1, precision))
                if sum(a[i]*d[h-i] - b[i]*c[h-i] for i in indices) % p:
                    return tuple(tuple(entry) for entry in (a, b, c, d))
    return None


def solve(p, e, initial, edges, *, lattices_only=False):
    if p < 2 or e < 1 or any(p % i == 0 for i in range(2, isqrt(p)+1)):
        raise ValueError('Use a prime p and positive e.')
    initial = tuple(tuple(x) for x in initial)
    edges = {ij: tuple(x) for ij, x in edges.items()}
    if any(not (0 <= i <= len(initial) and 0 <= j <= len(initial))
           for i, j in edges):
        raise ValueError('Vertex out of range.')
    for pair in (*initial, *edges.values()):
        if len(pair) != 2 or not 0 <= pair[0] <= pair[1]:
            raise ValueError('Use increasing pairs of nonnegative integers.')
        if not lattices_only and pair[1] > e // (p-1):
            return None
    lattices = [ROOT]

    def visit():
        if any(relative(lattices[i], lattices[j]) != pair
               for (i, j), pair in edges.items() if max(i, j) < len(lattices)):
            return None
        if len(lattices) > len(initial):
            if lattices_only:
                return tuple(lattices)
            f = frobenius(p, e, lattices)
            return None if f is None else (tuple(lattices), f)
        for lattice in choices(p, initial[len(lattices)-1]):
            lattices.append(lattice)
            witness = visit()
            lattices.pop()
            if witness is not None:
                return witness
        return None

    return visit()


def check():
    for p, e in ((2, 1), (2, 2), (2, 3), (3, 4), (3, 6)):
        h = e // (p-1)
        pairs = list(combinations_with_replacement(range(h+1), 2))
        count = ok = 0
        for a, b, c in product(pairs, repeat=3):
            expected = (sum(c) == sum(a)+sum(b) and
                        a[0]+b[0] <= c[0] <= min(a[0]+b[1], a[1]+b[0]))
            found = solve(p, e, (a, c), {(1, 2): b}) is not None
            assert found == expected, (p, e, a, b, c)
            count += 1
            ok += found
        print(f'p={p}, e={e}, H={h}: {ok} of {count} triples within the cap occur')
    initial = ((0, 1), (0, 2), (1, 3), (1, 3))
    edges = {(1, 2): (0, 1), (2, 3): (0, 2), (1, 3): (1, 2), (1, 4): (0, 3)}
    for p in (2, 3):
        e = 3*(p-1)
        assert solve(p, e, initial, edges, lattices_only=True)
        assert solve(p, e, initial, edges) is None
        assert solve(p, e+1, initial, edges)
        print(f'Five vertices at p={p}: lattices at e={e}, common F first at e={e+1}')


if __name__ == '__main__':
    if len(sys.argv) == 1:
        check()
    elif len(sys.argv) == 6:
        try:
            p, e = map(int, sys.argv[1:3])
            a, b, c = (tuple(map(int, x.split(','))) for x in sys.argv[3:])
            witness = solve(p, e, (a, c), {(1, 2): b})
        except ValueError as error:
            sys.exit(str(error))
        if witness is None:
            sys.exit('No realization.')
        print('Lattices (a, b, z):', witness[0])
        print('F in row order:', witness[1])
    else:
        sys.exit(__doc__)
