"""Direct ideal checks for the long Weierstrass identities (Python 3).

Enumerate lines and factor each intersection polynomial, without using the
group law or formulas for slopes. Check each ideal equality as a pair of
rank-two submodules of k[x] + k[x] y via membership and determinant ideals.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product


def check(p):
    k = range(p)
    stats = Counter()

    def pol(*a):
        a = [x % p for x in a]
        while a and not a[-1]:
            a.pop()
        return tuple(a)

    @lru_cache(maxsize=100000)
    def add(a, b):
        x, y = (a, b) if len(a) >= len(b) else (b, a)
        return pol(*(list(i+j for i, j in zip(x, y)) + list(x[len(y):])))

    @lru_cache(maxsize=100000)
    def neg(a):
        return pol(*(-t for t in a))

    @lru_cache(maxsize=100000)
    def mul(a, b):
        if not a or not b:
            return ()
        c = [0] * (len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] += x*y
        return pol(*c)

    @lru_cache(maxsize=100000)
    def rem(a, b):
        assert b
        t = pow(b[-1], -1, p)
        while len(a) >= len(b):
            coeff = (0,) * (len(a)-len(b)) + ((-a[-1]*t) % p,)
            a = add(a, mul(b, coeff))
        return a

    @lru_cache(maxsize=100000)
    def gcd(a, b):
        while b:
            a, b = b, rem(a, b)
        return mul(a, (pow(a[-1], -1, p),)) if a else ()

    def ev(a, z):
        r = 0
        for t in reversed(a):
            r = (r*z+t) % p
        return r

    def derivative(a):
        return pol(*(j*x for j,x in enumerate(a) if j))

    def xminus(a):
        return pol(-a, 1)

    # Monic cubic to its three roots, with repetitions.
    roots = {mul(mul(xminus(a), xminus(b)), xminus(c)): (a,b,c)
             for a,b,c in combinations_with_replacement(k,3)}

    def determinant_index(gens, target):
        # Every column already lies in the claimed ideal. Its determinant
        # ideal can only become smaller upon taking the generated submodule.
        # Stop when a partial gcd has reached the target.
        divisor = ()
        for (r,s), (u,v) in combinations(gens,2):
            divisor = gcd(divisor, add(mul(r,v),neg(mul(s,u))))
            if divisor == target:
                return
        raise AssertionError((p, gens, target, divisor))

    for a1,a2,a3,a4,a6 in product(k, repeat=5):
        f,c = pol(a6,a4,a2,1),pol(a3,a1)
        # Smoothness over the algebraic closure, computed by the Jacobian.
        if p == 2:
            # c=0 gives an inseparable curve with a singular affine point.
            # Otherwise a zero of c is simple, or c is a nonzero constant.
            if not c or (a1 and ev(f,a3) == ev(derivative(f),a3)**2 % p):
                continue
        else:
            disc = add(mul(c,c),mul((4%p,),f))
            if gcd(disc,derivative(disc)) != (1,):
                continue
        stats['models'] += 1

        def prod_ideals(points):
            # Multiply each current generator by x−a and y−b, reducing y².
            gens = [((1,),())]
            for a,b in points:
                old, gens = gens, []
                t,u = xminus(a),pol(-b)
                for r,s in old:
                    gens.append((mul(t,r),mul(t,s)))
                    gens.append((add(mul(u,r),mul(s,f)),add(r,mul(s,add(u,neg(c))))))
            return gens

        for a,b in product(k,repeat=2):
            ca,fa = ev(c,a),ev(f,a)
            if (b*b+ca*b-fa) % p:
                continue
            opposite = (-b-ca) % p
            t = xminus(a)
            points = ((a,b),(a,opposite))
            gens = prod_ideals(points)
            assert all(not rem(r,t) and not rem(s,t) for r,s in gens)
            determinant_index(gens,mul(t,t))
            stats['vertical products'] += 1
            stats['ramified'] += int(b == opposite)
            for r,s in product(k,repeat=2):
                # The reduced reflected factor is y + ca + b.
                const = ((ca+b)*r+fa*s) % p
                linear = (r+b*s) % p
                assert (const == linear == 0) == ((r+b*s)%p == 0)
                stats['annihilator tests'] += 1

        for m,n in product(k,repeat=2):
            line = pol(n,m)
            triple = add(f,neg(mul(line,add(line,c))))
            if triple not in roots:
                continue
            xx = roots[triple]
            stats['split lines'] += 1
            stats['double and simple'] += int(len(set(xx)) == 2)
            stats['flexes'] += int(len(set(xx)) == 1)
            for L in (line,neg(add(line,c))):
                assert triple == add(f,neg(mul(L,add(L,c))))
                gens = prod_ideals([(x,ev(L,x)) for x in xx])
                assert all(not rem(add(r,mul(L,s)),triple) for r,s in gens)
                determinant_index(gens,triple)
                stats['chord products'] += 1
    assert stats['models'] == (p-1)*p**4
    print('F_'+str(p),dict(stats),flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true", help="Include every model over F7.")
    fields = (2, 3, 5, 7) if parser.parse_args().extended else (2, 3, 5)
    for p in fields:
        check(p)
