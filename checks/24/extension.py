"""Exact checks for the two-sided first-order construction in KP.

Python 3.10+, standard library. Run with assertions enabled. Vectors over
a prime field are stored as digits with the constant coefficient first.
We enumerate projective x and test whole subspaces of y collectively.
For small dimensions we also test every pair, including the final shear.
"""

from collections import Counter
from itertools import product


def proj(q, n):
    """A normalized list of projective representatives."""
    for i in range(n):
        for tail in product(range(q), repeat=n-i-1):
            yield (0,)*i + (1,) + tail


def tables(q, m):
    """Field of size q**m via a primitive polynomial, certified by its orbit."""
    size = q**m
    vals = range(size)
    powers = [q**i for i in range(m)]
    digits = [[x // power % q for power in powers] for x in vals]
    add = [[sum(((a+b) % q)*p for a,b,p in zip(u,v,powers))
            for v in digits] for u in digits]
    scalar = [[sum((a*d % q)*p for d,p in zip(u,powers)) for u in digits]
              for a in range(q)]
    # Seek u^m = c for c with m coefficients. An orbit of size q^m-1
    # under multiplication by u guarantees a field.
    for c in range(1, size):
        x, orbit = 1, []
        logs = [-1]*size
        while x != 0 and logs[x] < 0:
            logs[x] = len(orbit)
            orbit.append(x)
            x = add[x*q % size][scalar[x//powers[-1]][c]]
        if x == 1 and len(orbit) == size-1:
            break
    assert len(orbit) == size-1 and x == 1
    mul = [[orbit[(logs[x]+logs[y]) % (size-1)] if x and y else 0
            for y in vals] for x in vals]
    return add, scalar, mul


def check(q, m, d, p, all_pairs=False):
    n, size = d+1, q**m
    L = n-m+p
    assert 1 <= p <= m and m <= d < (p+1)*m
    assert L <= size and L-p < (q**(m-p+1)-1)//(q-1)
    add, scalar, mul = tables(q,m)

    # Embed x as a polynomial of degree at most p and evaluate at 0,...,L-1.
    def evaluations(x):
        coeffs = [sum(u*q**i for i,u in enumerate(x[a:a+m])) for a in range(0,n,m)]
        out = []
        for j in range(L):
            z = 0
            for a in reversed(coeffs):
                z = add[mul[z][j]][a]
            out.append(z)
        return out

    def enlarge(span, avoid):
        for v in range(1,size):
            if v in span:
                continue
            candidate = {add[a][scalar[c][v]] for c in range(q) for a in span}
            if not (avoid & candidate):
                assert len(candidate) == q*len(span)
                return v, candidate
        raise AssertionError('No extension')

    hist, pairs = Counter(), 0
    if all_pairs:
        units = [tuple(int(i == j) for i in range(n)) for j in range(n)]

    def linear(x, cols):
        v = 0
        for a,w in zip(x,cols):
            v = add[v][scalar[a][w]]
        return v

    def corrected_column(x):
        values = evaluations(x)
        bad = [j for j,w in enumerate(values) if w == 0]
        k = len(bad)
        assert k <= p
        span, good = {0}, set(values)-{0}
        column = [0]*n
        for j in bad:
            column[j], span = enlarge(span, good)
        # If y starts at a bad index, the first term lies in a linearly
        # independent sum with a nonzero coefficient. If it starts at a
        # good index, cancellation would put -B_j(x) in this same span.
        assert len(span) == q**k and not (span & good)
        for j in range(L,n):
            column[j], span = enlarge(span, set())
        # A nonzero tail cannot cancel the initial part. Here b_y = 0.
        assert len(span) == q**(k+n-L)
        return column, values, k

    # Subtract the matrix of columns at coordinate vectors, adding the
    # opposite change to the rows. This must preserve every pairing.
    if all_pairs:
        ys = list(proj(q, n))
        shear = {u: corrected_column(u)[0] for u in units}
    for x in proj(q,n):
        column, values, k = corrected_column(x)
        hist[k] += 1
        if not all_pairs:
            continue
        diff = [linear(x, (shear[u][j] for u in units)) for j in range(n)]
        normalized = [add[v][scalar[-1][z]] for v,z in zip(column,diff)]
        if x in shear:
            assert not any(normalized)
        for y in ys:
            j = next(i for i,a in enumerate(y) if a)
            value = values[j] if j < L and not any(y[L:]) else 0
            result = add[linear(y,column)][value]
            assert result != 0
            assert result == add[linear(y,normalized)][add[value][linear(y,diff)]]
            pairs += 1
    assert sum(hist.values()) == (q**n-1)//(q-1)
    print(f'q={q} m={m} d={d} p={p}   x={sum(hist.values())}'
          f'   by zero count={sorted(hist.items())}   individual pairs={pairs}')


if __name__ == '__main__':
    check(2, 2, 3, 1, True)
    check(2, 3, 5, 1, True)
    check(3, 2, 3, 1, True)
    check(2, 4, 8, 2, True)
    check(2, 4, 9, 2)
    check(2, 5, 14, 2)
    check(2, 5, 10, 3)
    check(2, 6, 18, 3)
    check(3, 4, 10, 2)
    check(5, 3, 7, 2)
