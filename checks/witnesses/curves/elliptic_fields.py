"""Check the short exact sequences and some Hom dimensions in Chapter 115.

Run python3 elliptic_fields.py for every smooth Weierstrass model over F2 and
F3. Add --extended to include every model over F5 and 128 models over F7.
The extended run takes several minutes on a single CPU. No packages required.

Use the equation y^2 + (a1*x + a3)*y = x^3 + a2*x^2 + a4*x + a6.
A field is given by its prime P. Points p are (x,y), with None at infinity.
All computations use the ground field. These checks cover examples only.
"""

import argparse
import random
from collections import Counter
from functools import lru_cache
from itertools import product


def smooth(P, a1, a2, a3, a4, a6):
    # The integral discriminant formula also works in characteristics 2 and 3.
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return (-b2 * b2 * b8 - 8 * b4**3 - 27 * b6 * b6 + 9 * b2 * b4 * b6) % P != 0


def inspect(E, dimensions, stats):
    P, a1, a2, a3, a4, a6 = E
    assert smooth(*E)
    fp = range(P)

    def c(a):
        return (a1 * a + a3) % P

    def f(a):
        return (a**3 + a2 * a * a + a4 * a + a6) % P

    pts = [None] + [
        (a, b) for a, b in product(fp, repeat=2) if (b * b + c(a) * b - f(a)) % P == 0
    ]

    def neg(p):
        if p is None:
            return None
        a, b = p
        return a, (-b - c(a)) % P

    def slope(p, q):
        a, b = p
        u, v = q
        if a != u:
            return (v - b) * pow(u - a, -1, P) % P
        assert p == q and q != neg(p)
        return (3 * a * a + 2 * a2 * a + a4 - a1 * b) * pow(2 * b + c(a), -1, P) % P

    def add(p, q):
        if p is None:
            return q
        if q is None:
            return p
        if p == neg(q):
            return None
        m = slope(p, q)
        a, b = p
        x = (m * m + a1 * m - a2 - a - q[0]) % P
        r = neg((x, (m * (x - a) + b) % P))
        assert r in pts
        return r

    # Indexed by the pole order 2*i or 2*i+3 for x^i or x^iy, respectively.
    # No independent element with weight 1 occurs.
    zero = ()
    one = ((0, 1),)
    x = ((2, 1),)
    y = ((3, 1),)

    def lin(*pairs):
        data = {}
        for mul, v in pairs:
            for weight, a in v:
                data[weight] = (data.get(weight, 0) + mul * a) % P
        return tuple((w, data[w]) for w in sorted(data) if data[w])

    def sub(a, b):
        return lin((1, a), (-1, b))

    @lru_cache(None)
    def prod(u, v):
        pieces = []
        for i, a in u:
            for j, b in v:
                w = i + j
                if (i & 1) and (j & 1):
                    term = (
                        (w, 1),
                        (w - 2, a2),
                        (w - 4, a4),
                        (w - 6, a6),
                        (w - 1, -a1),
                        (w - 3, -a3),
                    )
                else:
                    term = ((w, 1),)
                pieces.append((a * b, term))
        return lin(*pieces)

    @lru_cache(None)
    def ap(p):
        return lin((1, x), (-p[0], one))

    @lru_cache(None)
    def bp(p):
        return lin((1, y), (-p[1], one))

    @lru_cache(None)
    def div(u, p):
        """Exact division by x - x(p) in the free k[x]-module with basis 1,y."""
        a = p[0]
        rest = dict(u)
        out = {}
        for w in range(max(rest, default=-1), 1, -1):
            t = rest.pop(w, 0)
            if not t:
                continue
            assert w != 3, ("failed division, odd degree", E, p, u)
            out[w - 2] = t
            rest[w - 2] = (rest.get(w - 2, 0) + t * a) % P
        assert not any(rest.values()), ("failed division", E, p, u, rest)
        return tuple(sorted(out.items()))

    def ev(w, p):
        a, b = p
        return (a ** (w // 2) if w % 2 == 0 else b * a ** ((w - 3) // 2)) % P

    @lru_cache(None)
    def basis(j, p):
        """For finite p subtract the value at p from each nonconstant monomial."""
        if p is None:
            return (one,) + tuple(((w, 1),) for w in range(2, j + 1))
        return tuple(lin((1, ((w, 1),)), (-ev(w, p), one)) for w in range(2, j + 2))

    @lru_cache(None)
    def co(u, j, p):
        """Check section membership before returning coordinates in this basis."""
        data = dict(u)
        if p is None:
            assert not data or max(data) <= j, (E, u, j, p)
            return [data.get(w, 0) for w in (0, *range(2, j + 1))]
        assert not data or max(data) <= j + 1, (E, u, j, p)
        assert sum(ev(w, p) * a for w, a in u) % P == 0, (u, p, E)
        return [data.get(w, 0) for w in range(2, j + 2)]

    def rank(rows):
        pivots = {}
        for row in rows:
            row = list(row)
            for i in range(len(row)):
                z = row[i] % P
                if z == 0:
                    continue
                if i not in pivots:
                    inv = pow(z, -1, P)
                    pivots[i] = [w * inv % P for w in row]
                    break
                row = [(a - z * b) % P for a, b in zip(row, pivots[i])]
        return len(pivots)

    def exact(A, B, C, D, inject, project, name):
        """Test 0 -> A -> B + C -> D -> 0, also checking commutation with x and y.

        An object (j,p) stands for N_j(p). A shift of three gives its target.
        The arrow 1 is automatic because the same formulas act at both vertices.
        """
        for shift in (0, 3):
            au, bu, cu, du = tuple((i + shift, p) for i, p in (A, B, C, D))
            U, V, W, Y = (basis(*v) for v in (au, bu, cu, du))
            assert len(U) + len(Y) == len(V) + len(W)
            I = []
            J = []
            for u in U:
                v, w = inject(u)
                I.append(co(v, *bu) + co(w, *cu))
                assert project(v, w) == zero, (E, A, B, C, D, name)
                if not shift:
                    for g in (x, y):
                        assert inject(prod(g, u)) == (prod(g, v), prod(g, w))
            for v, w in [(v, zero) for v in V] + [(zero, w) for w in W]:
                z = project(v, w)
                J.append(co(z, *du))
                if not shift:
                    for g in (x, y):
                        assert project(prod(g, v), prod(g, w)) == prod(g, z)
            assert rank(I) == len(U) and rank(J) == len(Y), (E, A, B, C, D, name)
        stats[name] += 1

    def line(p, q, t):
        """The secant or tangent through p and q, and its reflection."""
        m = slope(p, q)
        n = (p[1] - m * p[0]) % P
        F = lin((1, y), (m + a1, x), (n + a3, one))
        G = lin((1, y), (-m, x), (-n, one))
        assert prod(F, G) == prod(prod(ap(p), ap(q)), ap(t))
        return F, G

    def first_step(d, p, t):
        q = add(t, neg(p))
        assert add(p, q) == t
        if p is None:
            inj = lambda u: (u, prod(ap(t), u))
            pr = lambda v, w: sub(w, prod(ap(t), v))
            typ = "first-p-origin"
        elif q is None:
            inj = lambda u: (u, u)
            pr = lambda v, w: sub(w, v)
            typ = "first-q-origin"
        else:
            F, G = line(p, q, t)
            inj = lambda u: (u, div(prod(F, u), p))
            pr = lambda v, w: sub(div(prod(G, w), t), prod(ap(q), v))
            typ = "first-tangent" if p == q else "first-secant"
            if p == q == neg(t):
                stats["of those, flex"] += 1
            if p == neg(p):
                stats["of those, p of order 2"] += 1
            # The reverse example uses an infinite-order t in the book.
            # Test just its exact sequence when p, -p and t are distinct.
            if d == dimensions[0] and p != neg(p) and t not in (p, neg(p)):
                exact(
                    (3, t),
                    (5, p),
                    (9, q),
                    (11, None),
                    lambda u: (prod(ap(p), u), lin((-1, div(prod(G, u), t)))),
                    lambda v, w: lin((1, v), (1, div(prod(F, w), q))),
                    "reverse-specialization",
                )
        exact((d - 1, p), (d, None), (d, t), (d + 1, q), inj, pr, typ)

    def second_step_and_vertical(d, p):
        if p is None:
            inj = lambda u: (u, prod(y, u))
            pr = lambda v, w: sub(w, prod(y, v))
            typ = "second-origin"
        else:
            a = ap(p)
            s = bp(p) if p == neg(p) else a
            inj = lambda u: (prod(a, u), prod(s, u))
            pr = lambda v, w: sub(w, div(prod(s, v), p))
            typ = "second-ramified" if p == neg(p) else "second-ordinary"
        exact((d - 2, None), (d - 1, p), (d + 1, neg(p)), (d + 2, None), inj, pr, typ)
        if p is not None:
            s = lin((1, y), (a1, x), (a3 + p[1], one))
            j = d - 2
            exact(
                (j, p),
                (j + 2, None),
                (j + 2, None),
                (j + 4, neg(p)),
                lambda u: (u, div(prod(s, u), p)),
                lambda v, w: sub(prod(ap(p), w), prod(s, v)),
                "vertical",
            )

    for d in dimensions:
        # A_O -> B, followed by the two steps for finite t.
        exact(
            (d - 2, None),
            (d, None),
            (d, None),
            (d + 2, None),
            lambda u: (u, prod(x, u)),
            lambda v, w: sub(w, prod(x, v)),
            "origin",
        )
        for p in pts:
            for t in pts[1:]:
                first_step(d, p, t)
            second_step_and_vertical(d, p)

    # Test the family at infinitesimal rational points and at every vertical
    # fibre, including ramified and non-split fibres, as 2D R-modules.
    probes = []
    for a, b in pts[1:]:
        tx = (2 * b + c(a)) % P
        ty = (3 * a * a + 2 * a2 * a + a4 - a1 * b) % P
        assert tx or ty
        probes.append(([[a, 0], [tx, a]], [[b, 0], [ty, b]]))
    for a in fp:
        probes.append(([[a, 0], [0, a]], [[0, f(a)], [1, (-c(a)) % P]]))
    for p in pts:
        for j in (2, 3, 4, 6) if p is None else (3, 4, 5):
            ht = j + 3
            for X, Y in probes:
                # A morphism is determined on the target section space by the
                # arrow 1. Impose the x and y equations on the smaller space.
                equations = []
                for u in basis(j, p):
                    for g, G in ((x, X), (y, Y)):
                        z = co(prod(g, u), ht, p)
                        c0 = co(u, ht, p)
                        for r in range(2):
                            equations.append(
                                [
                                    (z[h] * (r == s) - G[r][s] * c0[h]) % P
                                    for h in range(ht)
                                    for s in range(2)
                                ]
                            )
                assert 2 * ht - rank(equations) == 2, (E, p, j, X, Y)
                stats["module equalities"] += 1
    stats["models"] += 1


def run(P, sample_size=None):
    models = [(P, *u) for u in product(range(P), repeat=5) if smooth(P, *u)]
    count = len(models)
    if sample_size is not None:
        models = random.Random(20261215 + P).sample(models, sample_size)
    stats = Counter()
    dims = (4, 5, 8)
    for model in models:
        inspect(model, dims, stats)
    assert stats["models"] == len(models)
    # The following categories are disjoint. The flex and order-two counts
    # below refer only to the first sequence in the two-step lemma.
    names = (
        "origin",
        "first-p-origin",
        "first-q-origin",
        "first-secant",
        "first-tangent",
        "second-origin",
        "second-ordinary",
        "second-ramified",
        "vertical",
        "reverse-specialization",
    )
    exact_count = sum(stats[key] for key in names)
    print(f"F_{P}  {len(models)}/{count} smooth models, d = {dims}", flush=True)
    print(
        f"  {exact_count} short exact sequences at both vertices, including "
        f"{stats['of those, flex']} flex cases and {stats['of those, p of order 2']} "
        f"first sequences at nonzero points of order two."
    )
    print(
        f"  {stats['module equalities']} Hom dimensions on two-dimensional modules verified.",
        flush=True,
    )


def main():
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "--extended", action="store_true", help="Also check F5 and a sample over F7."
    )
    args = parser.parse_args()
    run(2)
    run(3)
    if args.extended:
        run(5)
        run(7, 128)


if __name__ == "__main__":
    main()
