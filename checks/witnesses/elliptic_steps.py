"""Exact tests for the two short sequences on Weierstrass cubics.

Exhaust all smooth equations over F_2 and F_3 and all rational choices of
the two points. Test further short and general equations over F_5 and F_7.
Check images, composites and ranks at both vertices. The formulas are
R-linear on fractions, so one formula is used on both section spaces.
Run without -O. Requires only Python 3.10 or later.
"""
from itertools import product
from collections import Counter
from functools import lru_cache


# Represent a polynomial by a dictionary, with keys equal to monomial
# weights. Each admissible positive weight has a unique normal monomial.
def add(*terms):
    result = {}
    for k, a in terms:
        for i, c in a.items():
            result[i] = (result.get(i, 0) + k*c) % prime
    return {w: c for w, c in result.items() if c}


def sub(a, b):
    return add((1, a), (-1, b))


def mul(a, b):
    result = {}
    for i, u in a.items():
        for j, v in b.items():
            if i % 2 and j % 2:
                for k, c in y_squared.items():
                    w = i + j - 6 + k
                    result[w] = (result.get(w, 0) + c*u*v) % prime
            else:
                w = i+j
                result[w] = (result.get(w, 0) + u*v) % prime
    return {w: c for w, c in result.items() if c}


def divide(a, P):
    """Exact division by x-a_P, also for an input vanishing to order two."""
    q = {}
    a = a.copy()
    while a:
        i = max(a)
        assert i >= 2 and i != 3, (P, a)
        v = a.pop(i)
        q[i-2] = v
        r = (a.get(i-2, 0) + P[0]*v) % prime
        if r:
            a[i-2] = r
        else:
            a.pop(i-2, None)
    return q


def ev(a, P):
    return sum(v*P[0]**((i-3*(i % 2))//2)*P[1]**(i % 2)
               for i, v in a.items()) % prime


@lru_cache(None)
def basis(d, P):
    if P is None:
        return [one] + [{i: 1} for i in range(2, d+1)]
    return [add((1, {i: 1}), (-ev({i: 1}, P), one)) for i in range(2, d+2)]


def contains(d, P, a):
    return (max(a, default=0) <= d + (P is not None) and
            (P is None or ev(a, P) == 0))


def rank(columns):
    reduced = {}
    for a in columns:
        while a:
            i = max(a)
            if i not in reduced:
                reduced[i] = add((pow(a[i], -1, prime), a))
                break
            a = add((1, a), (-a[i], reduced[i]))
    return len(reduced)


def check(source, left, right, target, inc, out):
    p, q = left
    r, s = right
    assert source[0]+target[0] == p+r
    columns = []
    for u in basis(*source):
        v, w = inc(u)
        assert contains(p, q, v) and contains(r, s, w)
        assert not out(v, w)
        columns.append({**v, **{-(i+1): a for i, a in w.items()}})
    assert rank(columns) == source[0]
    columns = [out(v, {}) for v in basis(p, q)] + [out({}, w) for w in basis(r, s)]
    assert all(contains(*target, u) for u in columns)
    assert rank(columns) == target[0]


def opposite(P):
    if P is None:
        return None
    return P[0], (-P[1]-ev(c, P)) % prime


def line(P, Q):
    if P == Q:
        x0, y0 = P
        m = ((3*x0**2+2*a2*x0+a4-a1*y0)*pow(2*y0+ev(c, P), -1, prime)) % prime
    else:
        m = ((P[1]-Q[1])*pow(P[0]-Q[0], -1, prime)) % prime
    return m, (P[1]-m*P[0]) % prime


def plus(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    if P == opposite(Q):
        return None
    m, n = line(P, Q)
    x0 = (m*m+a1*m-a2-P[0]-Q[0]) % prime
    return opposite((x0, (m*x0+n) % prime))


def vertical(P):
    return add((1, x), (-P[0], one))


def sequences(d, P, T):
    Q = plus(T, opposite(P))
    assert Q in points and plus(P, Q) == T

    def first(inc, out):
        check((d-1, P), (d, None), (d, T), (d+1, Q), inc, out)

    def second(inc, out):
        check((d-2, None), (d-1, P), (d+1, opposite(P)), (d+2, None), inc, out)

    if P is None:
        at = vertical(T)
        first(lambda u: (u, mul(at, u)), lambda v, w: sub(w, mul(at, v)))
        stats["origin"] += 1
    elif Q is None:
        first(lambda u: (u, u), lambda v, w: sub(w, v))
        stats["equal"] += 1
    else:
        m, n = line(P, Q)
        ell = add((m, x), (n, one))
        f, g = add((1, y), (1, c), (1, ell)), sub(y, ell)
        aq = vertical(Q)
        assert mul(f, g) == mul(mul(vertical(P), aq), vertical(T))
        first(lambda u: (u, divide(mul(f, u), P)),
              lambda v, w: sub(divide(mul(g, w), T), mul(aq, v)))
        stats["tangent" if P == Q else "chord"] += 1

    if P is None:
        second(lambda u: (u, mul(y, u)), lambda v, w: sub(w, mul(y, v)))
    else:
        ap = vertical(P)
        s = ap
        if P == opposite(P):
            stats["order two"] += 1
            s = add((1, y), (-P[1], one))
        second(lambda u: (mul(ap, u), mul(s, u)),
               lambda v, w: sub(w, divide(mul(s, v), P)))


def smooth(field):
    """F=F_x=F_y=0 has no geometric solutions iff discriminant is a unit."""
    b2 = a1*a1+4*a2
    b4 = a1*a3+2*a4
    b6 = a3*a3+4*a6
    b8 = a1*a1*a6+4*a2*a6-a1*a3*a4+a2*a3*a3-a4*a4
    return (-b2*b2*b8-8*b4**3-27*b6**2+9*b2*b4*b6) % field


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    one, x, y = {0: 1}, {2: 1}, {3: 1}
    stats = Counter()
    for prime in (2, 3, 5, 7):
        systems = product(range(prime), repeat=5) if prime < 5 else [
            (0, 0, 0, 0, -2), (0, 0, 0, -1, 0), (1, 2, 1, 2, 0), (2, 1, 0, 1, 3)]
        cases = pairs = 0
        for a1, a2, a3, a4, a6 in systems:
            if not smooth(prime):
                continue
            cases += 1
            c = add((a1, x), (a3, one))
            y_squared = add((1, {6: 1}), (a2, {4: 1}), (a4, x), (a6, one), (-1, mul(c, y)))
            points = [None] + [p for p in product(range(prime), repeat=2)
                               if (p[1]**2-ev(y_squared, p)) % prime == 0]
            basis.cache_clear()
            for d in (4, 7, 5, 8):
                check((d-2, None), (d, None), (d, None), (d+2, None),
                      lambda u: (u, mul(x, u)), lambda v, w: sub(w, mul(x, v)))
                for P in points[1:]:
                    s = add((1, y), (1, c), (P[1], one))
                    ap = vertical(P)
                    check((d, P), (d+2, None), (d+2, None), (d+4, opposite(P)),
                          lambda u: (u, divide(mul(s, u), P)),
                          lambda v, w: sub(mul(ap, w), mul(s, v)))
                for P, T in product(points, points[1:]):
                    sequences(d, P, T)
                    pairs += 1
        print(f"F_{prime} checked {cases} cubics and {pairs} point/degree choices.")
    print("Cases (order two overlaps other rows)", dict(stats))
    assert all(stats[n] > 0 for n in ("origin", "equal", "tangent", "chord", "order two"))

