"""Evaluate the unrestricted orbit factor in §17 and cross-check small cases.

python3 checks/orbits8.py p q N D    where e = 2*p*N + D
No arguments runs the finite comparisons. No third-party dependencies.
"""
import sys
from itertools import product
from math import isqrt


def factors(p, q, N, D):
    """Contributions from zero, rank one and rank two, in units of c_N."""
    if p < 2 or any(p % i == 0 for i in range(2, isqrt(p) + 1)):
        raise ValueError("p must be prime")
    u = q
    while u > 1 and u % p == 0:
        u //= p
    if q <= 1 or u != 1 or N < 1 or D < 0:
        raise ValueError("require q=p^f with f,N positive and D nonnegative")
    ans = [0, 0, 0]
    for j, l, c in product(range(D+1), repeat=3):
        def gap(i):
            v, r = divmod(i, p-1)
            return v if r == 0 and v >= N else 0
        a, b = gap(l-j), gap(c-l)
        m = min(a, b)

        def box(X, Z, regular):
            if not regular:
                return q ** (l-X+c-Z)
            w = min(c+m, p*b+X, a+Z)
            cut = min(m, max(N, (w-j+p-1)//p))
            return q ** (l-X-Z-m+w) * q ** (m-cut)

        rho = min(l, max(0, j+l+c-D))
        for X in range(max(0, j+l-D), l+1):
            Z = max(0, l+c-D, rho-X)
            assert Z <= c
            for regular in ([False, True] if m else [False]):
                count = box(X, Z, regular)
                if X < l:
                    count -= box(X+1, Z, regular)
                assert count >= 0
                count *= q**min(c, D-j)
                ans[2 if regular else 0] += count
                if not regular and gap(c-j):
                    ans[1] += count
    return tuple(ans)


def c_factor(p, q, N):
    return (p-1) * q**(8*(N-1)+3) * (q*q-1) * (q**3-1)


def hermite(p, D):
    """Brute force in F_p[u], dividing the rows of u^D I by H in order."""
    def residues(e):
        return product(range(p), repeat=e)
    def divide(v, d):
        return all(s % p == 0 for s in v[:d])
    for j, l, c in product(range(D+1), repeat=3):
        for z in residues(c):
            if not divide([0]*(D-l)+list(z), c):
                continue
            for x in residues(l):
                first = [0]*(D-j)+list(x)
                if not divide(first, l):
                    continue
                second = first[l:]
                tmp = [0]*c
                for i, a in enumerate(second[:c]):
                    for k, b in enumerate(z[:c-i]):
                        tmp[i+k] += a*b
                for y in residues(c):
                    rem = [0]*(D-j)+list(y)
                    if divide([s-t for s,t in zip(tmp,rem)], c):
                        yield j,l,c,x,y,z


def direct(p, N, D):
    z0 = z1 = z2 = 0
    for j,l,c,x,y,z in hermite(p,D):
        z0 += 1
        for s in range(N, D+1):
            z1 += int((p-1)*s+j == c)
        for a,b in product(range(N,D+1), repeat=2):
            if j+p*a != l+a or l+p*b != c+b:
                continue
            m = min(a,b)
            for rest in product(range(p), repeat=m-N):
                v = (0,)*N + rest
                out = [0]*(c+m)
                for seq,shift,stride,sign in [(v,j,p,1),(x,p*b,1,1),
                                              (z,a,1,-1),(v,c,1,-1)]:
                    for i, coeff in enumerate(seq):
                        if shift+i*stride < len(out):
                            out[shift+i*stride] += sign*coeff
                z2 += all(s % p == 0 for s in out)
    return z0, z1, z2


def binary_check():
    """Independently count orbits at D=N=1 by changing the basis one digit.

    Cosets at level one are represented by U diag(1,...,1,u,...,u) V^-1.
    There are 168 choices of V at each rank. The corresponding multiplicity
    per coset is constant for fixed rank, so we sum over distinct pairs of
    leading matrices (M,Q). These determine the translation on the next
    coefficient. No nilpotent normal forms or Hermite indices enter here.
    """
    def matmul(A,B):
        return tuple(sum(A[3*i+k]*B[3*k+j] for k in range(3)) % 2
                     for i in range(3) for j in range(3))
    I = (1,0,0,0,1,0,0,0,1)
    def xor(a,b):
        return tuple(x ^ y for x,y in zip(a,b))
    def column(A,i):
        return A[i::3]
    def rank(rows):
        pivots = {}
        for row in rows:
            r = sum(t << i for i,t in enumerate(row))
            while r:
                k = r.bit_length()
                if k not in pivots:
                    pivots[k] = r
                    break
                r ^= pivots[k]
        return len(pivots)
    gl = [M for M in product((0,1),repeat=9) if
          rank(column(M,i) for i in range(3)) == 3]
    inv = {U:next(V for V in gl if matmul(U,V)==I) for U in gl}
    assert len(gl) == 168
    A = xor(I,(0,1,0,0,0,0,0,0,0))
    orbit = {matmul(matmul(U,A),inv[U]) for U in gl}
    assert len(orbit) == 21
    units = [tuple(int(j==i) for j in range(9)) for i in range(9)]
    total = 0
    for n in range(4):
        P = tuple(int(i==j and i<n) for i in range(3) for j in range(3))
        Q = xor(I,P)
        pairs = set()
        for U in gl:
            up,qu = matmul(U,P),matmul(Q,inv[U])
            for V in gl:
                pairs.add((matmul(up,inv[V]),matmul(V,qu)))
        # Uniform weights at each rank by the left and right group actions.
        cosets = (1,7,7,1)[n]*len(gl)
        assert cosets % len(pairs) == 0
        for M,L in pairs:
            dim = rank(xor(Y,matmul(M,matmul(Y,L))) for Y in units)
            total += cosets//len(pairs) * 2**(9-dim)
    assert total == 4032 == c_factor(2,2,1)*sum(factors(2,2,1,1))
    print("F2, N=1: transvection class",len(orbit),"unrestricted orbits",total)
    print("F2, N=1: e=2,3,4,5 per solution",1,2,2+len(gl),2+total)
    # At N=2 the next coefficient is arbitrary and the gauge has order 2.
    full = len(gl)*512//2
    for a, header in [(1,"x=0"),(2,"x^2=0")]:
        values = [1, 2, 2+256*a, 2+512*a, 2+(512+full)*a]
        print("F2, N=2:",header,"e=4 through 8",*values)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        for p,N,D in [(2,1,d) for d in range(6)]+[(2,2,4),(3,1,2),(3,1,3)]:
            ans = factors(p,p,N,D)
            assert ans == direct(p,N,D)
            print("p=%d N=%d D=%d:"%(p,N,D),*ans)
        binary_check()
    elif len(sys.argv) == 5:
        args = tuple(map(int,sys.argv[1:]))
        terms = factors(*args)
        print("Contributions in units of c_N (zero, rank one, rank two):", *terms)
        print("K =", c_factor(*args[:3])*sum(terms))
    else:
        raise SystemExit(__doc__)
