"""Exercise the two point-ideal formulas over k[z]/z^3, k = F4 or F8.

The cube-zero ring need not be a domain. The ideal products and the
divided-difference identities persist under this substitution, whereas
the kernel arguments involving cancellation are in the coordinate ring.
"""

from itertools import product
from collections import Counter
from random import Random


def check(degree, modulus, cap=None):
    q = 2**degree
    k = range(q)
    A = range(q**3)
    stats = Counter()

    # The moduli are x^2+x+1 and x^3+x+1, both irreducible. Addition is XOR.
    def mul_field(x,y):
        u = 0
        while y:
            if y & 1:
                u ^= x
            y >>= 1
            x <<= 1
            if x >= q:
                x ^= modulus
        return u
    kprod = [[mul_field(x,y) for y in k] for x in k]
    inv = [r.index(1) if i else None for i,r in enumerate(kprod)]

    def mul_ring(x,y):
        x0,x1,x2 = x%q, x//q%q, x//(q*q)
        y0,y1,y2 = y%q, y//q%q, y//(q*q)
        return (kprod[x0][y0] + q * (kprod[x0][y1] ^ kprod[x1][y0]) +
                q*q * (kprod[x0][y2] ^ kprod[x1][y1] ^ kprod[x2][y0]))
    M = [[mul_ring(x,y) for y in A] for x in A]
    val = [0 if x%q else 1 if x//q%q else 2 if x else 3 for x in A]

    models = list(product(k,repeat=5))
    if cap:
        Random(31415).shuffle(models)
    for a1,a2,a3,a4,a6 in models:
        if cap and stats["models"] >= cap:
            break

        def C(x):
            return M[a1][x] ^ a3

        def cubic(x):
            return M[M[x][x]][x ^ a2] ^ M[x][a4] ^ a6

        # In characteristic two both partials vanish at just one candidate
        # if a1 != 0. For a1=0, smoothness is equivalent to a3 != 0.
        if a1:
            h = M[a3][inv[a1]]
            z = M[M[h][h] ^ a4][inv[a1]]
            if M[z][z] == cubic(h):
                continue
        elif not a3:
            continue
        stats['models'] += 1

        points = [(x,y) for x,y in product(k,repeat=2) if M[y][y ^ C(x)] == cubic(x)]
        lifts = [(x,y) for x,y in product(A,repeat=2) if M[y][y ^ C(x)] == cubic(x)]
        assert len(lifts) == q*q*len(points)
        stats['lifts'] += len(lifts)
        for a,b in points:
            B = b ^ C(a)
            assert (a,B) in points
            constant = M[a][a ^ a2] ^ a4 ^ M[a1][b]
            if b == B:
                assert M[a][a] ^ M[a ^ a2][a] ^ constant
                stats['ramified points'] += 1
            for x,y in lifts:
                D = M[x][x] ^ M[a ^ a2][x] ^ constant
                assert M[y ^ b][y ^ C(x) ^ b] == M[x ^ a][D]
                j = min(val[x ^ a],val[y ^ b])
                jneg = min(val[x ^ a],val[y ^ B])
                assert min(3,j+jneg) == val[x ^ a]
                stats['vertical products'] += 1

            for c,d in points:
                if (c,d) == (a,B):
                    continue
                if a == c:
                    assert b == d
                    m = M[M[a][a] ^ a4 ^ M[a1][b]][inv[C(a)]]
                else:
                    m = M[b ^ d][inv[a ^ c]]
                h = M[m][m ^ a1] ^ a2 ^ a ^ c
                z = M[m][h ^ a] ^ b ^ C(h)
                assert (h,z) in points
                for x,y in lifts:
                    G = y ^ M[m][x ^ a] ^ b
                    F = G ^ C(x)
                    assert M[F][G] == M[M[x ^ a][x ^ c]][x ^ h]
                    assert F == (y ^ B ^ M[x ^ a][a1 ^ m])
                    j = min(val[x ^ a],val[y ^ b])
                    k1 = min(val[x ^ c],val[y ^ d])
                    t = min(val[x ^ h],val[y ^ z])
                    jn = min(val[x ^ a],val[y ^ B])
                    kn = min(val[x ^ c],val[y ^ d ^ C(c)])
                    tn = min(val[x ^ h],val[y ^ z ^ C(h)])
                    assert val[G] == min(3,j+k1+tn)
                    assert val[F] == min(3,jn+kn+t)
                    stats['chord pairs'] += 1
    assert stats['models'] == (cap or (q-1)*q**4)
    print('F_'+str(q)+'[z]/z^3',dict(stats),flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    check(2,7)
    check(3,11,32)
