#!/usr/bin/env python3
"""Exact finite checks for Large minimum indices without local obstructions.

The quartic congruence search is exhaustive. The higher-degree tests sample
determinants and independently multiply the conjugate differences. No search
for integral generators or numerical approximation enters the tests.
"""
from itertools import permutations, product
from math import gcd, isqrt, prod
from random import Random


def check(condition):
    if not condition:
        raise ArithmeticError("failed arithmetic check")


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def det(rows):
    """Integer determinant by fraction-free elimination with row pivots."""
    a = [list(row) for row in rows]
    sign = last = 1
    n = len(a)
    for i in range(n - 1):
        if not a[i][i]:
            j = next((j for j in range(i+1, n) if a[j][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign *= -1
        pivot = a[i][i]
        for j in range(i+1, n):
            for k in range(i+1, n):
                a[j][k], r = divmod(pivot*a[j][k] - a[j][i]*a[i][k], last)
                check(not r)
        last = pivot
    return sign * a[-1][-1]


def mul(x, y, a, b):
    """In the integral basis e_i = alpha^i / b^floor(2i/n)."""
    n = len(x)
    z = [0]*n
    for i, u in enumerate(x):
        for j, v in enumerate(y):
            c, k = divmod(i+j, n)
            d = 2*c + 2*k//n - 2*i//n - 2*j//n
            check(d >= 0)
            z[k] += u*v*a**c*b**d
    return z


def powers(x, a, b):
    n = len(x)
    rows = [[1] + [0]*(n-1)]
    for _ in range(1, n):
        rows.append(mul(rows[-1], x, a, b))
    return rows


def relative(rows, a):
    """Leibniz determinant over Z[sqrt(a)], followed by the quadratic norm."""
    k = len(rows)//2
    real = imag = 0
    for p in permutations(range(k)):
        s = sum(i > j for r, i in enumerate(p) for j in p[r+1:])
        u, v = (-1)**s, 0
        for i, j in enumerate(p):
            x, y = rows[i][j], rows[i][j+k]
            u, v = u*x + a*v*y, v*x + u*y
        real += u
        imag += v
    return real**2 - a*imag**2


def quartic(q, upper):
    b = 3
    a = 2*q
    check(prime(q) and q > 2*b**6 and q % 3 == 2)
    # At b the scalar derivative vanishes, but the t derivative is a unit.
    check((9 + 8*q - 1) % b == 0 and (32*q) % b != 0)
    # At 2 lift a cube root of b. At q, cubing is bijective.
    check(gcd(q-1, 3) == 1)
    forms = []
    for t in range(upper+1):
        value = det(powers([0, 1, t, 0], a, b))
        check(value == b*b + 4*a*t**4)
        forms.append(value)
    witnesses = {}
    for p in range(5, 6**4+1):
        if prime(p):
            # The nonzero sixth powers in F_p are exactly these roots of unity.
            power = (p-1)//gcd(6, p-1)
            witnesses[p] = next(t for t, f in enumerate(forms) if pow(f, power, p) == 1)
    print("Quartic x^4 -", a*b*b, "minimum", b*b)
    if q == 28901:
        check(q % 5 == 1)
        residues = [pow(p, (q-1)//5, q) for p in (2,3,5,7)]
        check(residues == [1,25362,1,1])
        for x in range(2):
            for y in range(2-x):
                check((2+2*x-y) % 5 != 0)
        print("Fifth-power test mod", q, "at 2, 3, 5, 7:", residues)
    print("Primes from 5 to 1296:", len(witnesses),
          "largest first witness (t, p):", max((t, p) for p, t in witnesses.items()))


def cubic():
    count = 0
    for p in (2, 3, 5, 7, 11, 13):
        indices = [(0, 1)] + [(1, t) for t in range(p)]
        for a, b, c, d in product(range(p), repeat=4):
            disc = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
            if disc % p == 0:
                continue
            values = [(a*x**3 + b*x*x*y + c*x*y*y + d*y**3) % p for x, y in indices]
            if p in (2, 3, 7) and values.count(0) != 1:
                continue
            smooth = set()
            for i, (x, y) in enumerate(indices):
                dx = (3*a*x*x + 2*b*x*y + c*y*y) % p
                dy = (b*x*x + 2*c*x*y + 3*d*y*y) % p
                if dx or dy:
                    smooth.update((values[i]*t**3) % p for t in range(1, p))
            check(set(range(1, p)) <= smooth)
            if p in (2, 3, 7):
                check(0 in smooth)
            count += 1
    print("Cubic forms checked for smooth unit representatives:", count)


def roots(n, p, precision):
    z = next(t for t in range(2, p) if pow(t,n,p) == 1
             and all(pow(t,i,p) != 1 for i in range(1,n)))
    for j in range(1, precision):
        z -= ((z**n-1)//p**j * pow(n*z**(n-1), -1, p) % p)*p**j
    check(pow(z, n, p**precision) == 1)
    return z


def orbit(x, a, b, s, z, p):
    """A for step s. Multiply b-scaled divided differences with X^n = a b^2."""
    n = len(x)
    m = p**n if p == b else p
    y = [1]+[0]*(n-1)
    for i in range(n):
        t = [x[r]*b**(1-2*r//n)*pow(z, i*(r-1), m)
             *sum(pow(z, s*j, m) for j in range(r)) % m for r in range(1,n)]
        w = [0]*n
        for r,u in enumerate(y):
            for j,v in enumerate(t):
                c,k = divmod(r+j,n)
                w[k] += u*v*(a*b*b)**c
        y = [u % m for u in w]
    check(all(u == 0 for u in y[1:]))
    if p == b:
        quotient, rem = divmod(y[0], b**(n-1))
        check(not rem)
        return quotient
    return y[0]*pow(b,1-n,p) % p


def higher():
    rng = Random(2026)
    count = 0
    for n in range(4,12):
        k = n//2
        b,q = [p for p in range(n+1,1000,n) if prime(p)][:2]
        a = q*prod(p for p in range(2,n+1) if prime(p) and n % p == 0)
        I = b**k
        alpha = [0,1]+[0]*(n-2)
        check(det(powers(alpha,a,b)) == I)
        second = alpha[:]
        if n % 2:
            v = k+1
            second = [int(i == v) for i in range(n)]
            seq = [(i*v)%n for i in range(n)]
            eps = (-1)**sum(u > w for i,u in enumerate(seq) for w in seq[i+1:])
            check(det(powers(second,a,b)) == eps*a**(k*k))
            rb,rq = roots(n,b,n),roots(n,q,1)
        else:
            second[k] = 1
            check((det(powers(second,a,b)) - (4*a)**(k*(k-1)//2)) % b == 0)
        for x in [alpha,second]+[[rng.randint(-2,2) for _ in range(n)] for _ in range(32)]:
            rows = powers(x,a,b)
            f = det(rows)
            if n % 2:
                check(f % b != 0 or f % I == 0)
                for p,z in [(b,rb),(q,rq)]:
                    value = 1
                    for s in range(1,k+1):
                        t = orbit(x,a,b,s,z,p)
                        value = value*t % p
                        U = pow(sum(pow(z,s*j,p) for j in range(v)), n, p)
                        expected = a**k*U*x[v]**n if p == b else b*x[1]**n
                        check((t-expected) % p == 0)
                    check((value-f) % p == 0)
            else:
                A = relative(rows,a)
                check((A-x[1]**(k*(k-1))) % q == 0)
                if A:
                    C,r = divmod(f,A)
                    check(not r)
                    check((C-I*x[1]**(k*k)) % q == 0)
                    check((C**(k-1)-I**(k-1)*A**k) % q == 0)
                else:
                    check(f == 0)
            count += 1
    print("Determinant and factor checks in degrees 4 through 11:", count)


if __name__ == "__main__":
    quartic(1487,28)
    quartic(28901,31)
    cubic()
    higher()
