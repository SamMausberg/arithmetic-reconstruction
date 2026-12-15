"""Test the homogeneous surface presentation by direct plane interpolation.

Use (Z/p^2)[i] with i^2 the Teichmueller lift of a nonsquare. For each
off-conic point, choose one lift of the norm scalar, solve for its plane,
and interpolate on the p+1 prime-field lines. No formula for the inverse
of the matrix of lifted coefficients is used.
"""
from itertools import product


def check(p):
    n, mod = (p - 1) // 2, p**2
    delta = next(a for a in range(2, p) if pow(a, n, p) == p - 1)
    delta_lift = pow(delta, p, mod)
    one, zero, i = (1, 0), (0, 0), (0, 1)
    field = list(product(range(p), repeat=2))

    def add(x, y):
        return ((x[0] + y[0]) % mod, (x[1] + y[1]) % mod)

    def sub(x, y):
        return ((x[0] - y[0]) % mod, (x[1] - y[1]) % mod)

    def mul(x, y):
        return ((x[0] * y[0] + delta_lift * x[1] * y[1]) % mod,
                (x[0] * y[1] + x[1] * y[0]) % mod)

    def power(x, d):
        value = one
        while d:
            if d & 1:
                value = mul(value, x)
            d //= 2
            x = mul(x, x)
        return value

    def conj(x):
        return (x[0], -x[1] % mod)

    def red(x):
        return (x[0] % p, x[1] % p)

    def inv(x):
        y = conj(x)
        return mul(y, (pow(mul(x, y)[0], -1, mod), 0))

    lifts = {a: power(a, mod) for a in field}
    assert all(red(x) == a and power(x, mod) == x for a, x in lifts.items())
    norms = {mul(a, conj(a))[0] % p: a for a in field if a != zero}
    assert len(norms) == p - 1

    def plane_basis(u, v, w):
        # Image of z -> z + conjugate(M z) equals the desired plane.
        vectors = []
        for x, y in [(one, zero), (i, zero), (zero, one), (zero, i)]:
            first = red(add(x, conj(add(mul(u, x), mul(v, y)))))
            second = red(add(y, conj(add(mul(v, x), mul(w, y)))))
            if (first, second) == (zero, zero):
                continue
            assert red(add(mul(u, first), mul(v, second))) == red(conj(first))
            assert red(add(mul(v, first), mul(w, second))) == red(conj(second))
            if not vectors:
                vectors.append((first, second))
            elif red(sub(mul(vectors[0][0], second), mul(vectors[0][1], first))) != zero:
                return vectors[0], (first, second)
        raise AssertionError("plane did not span")

    def interpolate(u, v, w):
        (x0, y0), (x1, y1) = plane_basis(u, v, w)
        points = [(x1, y1)] + [(add(x0, mul((t, 0), x1)),
                                add(y0, mul((t, 0), y1))) for t in range(p)]
        # Weight one under simultaneous prime-field scaling leaves degrees 1,p.
        rows = []
        for x, y in points:
            x, y = lifts[red(x)], lifts[red(y)]
            mixed = [mul(power(x, j), power(y, p-j)) for j in range(1, p)]
            rows.append([x, y] + mixed + [power(x, p), power(y, p)])
        for j in range(p+1):
            pivot = next(r for r in range(j, p+1) if red(rows[r][j]) != zero)
            rows[j], rows[pivot] = rows[pivot], rows[j]
            c = inv(rows[j][j])
            rows[j] = [mul(c, z) for z in rows[j]]
            for r in range(p+1):
                if r != j:
                    c = rows[r][j]
                    rows[r] = [sub(a, mul(c, b)) for a, b in zip(rows[r], rows[j])]
        assert rows[0][-1] == rows[1][-2]
        return rows[0][-2], rows[1][-1], mul(rows[1][-2], inv(i))

    def conic_form(x, y, z):
        answer = zero
        for t in range(2*n):
            a, b = (t+n+1, t) if t < n else (t-n, t+1)
            term = mul(mul(power(x, a), power(y, b)), power(z, 3*n-a-b))
            answer = add(answer, mul((pow(delta_lift, -t, mod), 0), term))
        return answer

    points = [(a, 1) for a in field] + [((1, t), 0) for t in range(p)] + [(i, 0)]
    conic, off = 0, 0
    for a, b in points:
        norm = (mul(a, conj(a))[0] - delta*b*b) % p
        form = conic_form(lifts[a], conj(lifts[a]), (b, 0))
        if norm == 0:
            conic += 1
            assert red(form) != zero
            continue
        off += 1
        assert form == zero
        eta = norms[pow(norm, -1, p)]
        u, v, w = mul(eta, a), mul(eta, (0, b)), mul(eta, conj(a))
        x, y, z = interpolate(u, v, w)
        assert (red(x), red(y), red(z)) == (red(u), red(w), red(mul(eta, (b, 0))))
        xp, yp, zp = [power(t, p) for t in (x, y, z)]
        assert mul(xp, x) == mul(yp, y)
        assert mul(xp, z) == mul(zp, y)
        assert mul(yp, z) == mul(zp, x)
        assert sub(mul(xp, x), mul((delta_lift, 0), mul(zp, z))) == one
        assert conic_form(x, y, z) == zero
    assert (conic, off) == (p+1, p*p)
    print("p", p, "nonsquare", delta, "conic", conic,
          "off conic", off, "five relations modulo", mod)


if __name__ == "__main__":
    for prime in (3, 5, 7, 11, 13, 17):
        check(prime)
