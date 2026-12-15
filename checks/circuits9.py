"""Exact rational checks for separating zero from a unit. Python 3."""
from fractions import Fraction
from itertools import product


def valuation(x, p):
    assert x
    n, d = x.numerator, x.denominator
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    while d % p == 0:
        v -= 1
        d //= p
    return v


def threshold(p, m):
    if m < 2:
        return m
    j = m - 2
    if p != 2 or j == 0:
        t = 2**j
    else:
        t = 1 if j == 1 else 2**j - j + 1
    return 2**(m - 1) + t


def compare(p, h, m):
    # Each pair consists of the actual outputs under the two additions.
    lam = Fraction(1 + p**h)
    products = 0

    def transport(x, direction=1):
        return x * lam**(direction * valuation(x, p)) if x else x

    def add(a, b):
        return a[0]+b[0], transport(transport(a[1], -1)+transport(b[1], -1))

    def repeat(n, a):
        # Sums of n copies. Apply transport once to the total.
        assert n > 0
        return n*a[0], transport(n*transport(a[1], -1))

    def mul(a, b):
        nonlocal products
        products += 1
        return a[0]*b[0], a[1]*b[1]

    X = (Fraction(1, p),)*2
    minus_one = (Fraction(-1),)*2
    if m == 1 or h == 1:
        result = mul(add(repeat(p, X), minus_one), X)
        assert products == 1
    else:
        d = 2**(m - 2)
        x = X
        for i in range(1, m - 1):
            x = mul(x, add(x, X) if p == 2 and i == 2 else x)
        u = x[0].numerator
        assert x[0].denominator == p**d and 0 < u < p**d
        y = mul(x, add(x, minus_one))
        q = add(repeat(p**d, y), repeat(p**d - u, x))
        result = mul(q, y)
        assert products == m
    assert result[0] == 0
    v = valuation(result[1], p)
    assert v == h - threshold(p, products)
    if h <= threshold(p, m):
        out = repeat(p**(-v), result)
        assert out[0] == 0 and valuation(out[1], p) == 0
    else:
        assert v == 1


if __name__ == "__main__":
    success = beyond = 0
    for p, m in product((2, 3, 5, 7, 11), range(1, 8)):
        limit = threshold(p, m)
        for h in range(1, limit + 2):
            compare(p, h, m)
            success += h <= limit
            beyond += h > limit
        if m == 7:
            print("p", p, "thresholds", [threshold(p, k) for k in range(1, 8)])
    print("zero and unit", success, "same construction one step beyond", beyond)
