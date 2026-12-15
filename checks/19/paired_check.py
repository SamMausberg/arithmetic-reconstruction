"""Exact check of the two Lagrangian graphs in mixed characteristic, p=2,3.

Compute the full generic character matrices in the monomial bases, then
apply the predicted row operations on the four algebra generators. Arithmetic
uses exact integer polynomials in a uniformizer subject to Phi_p(1+pi^h)=0.
All character matrices carry the same harmless unit factor (p-1)^5.
"""
from collections import defaultdict
from itertools import product
from math import comb, factorial


def reduce_power(p, n):
    return (n - 1) % (p - 1) + 1 if n else 0


def inverse_basis(p, indices):
    # Expand x^I in products of u=(x1+pi*x3,x2-pi*x4,x3,x4) by triangular
    # elimination. The coefficient of u^J has pi-degree I1+I2-J1-J2.
    change = {}
    for a, b, c, d in indices:
        row = defaultdict(int)
        row[a, b, c, d] = 1
        for i, j in product(range(a + 1), range(b + 1)):
            if i + j == 0:
                continue
            lower = (a - i, b - j, reduce_power(p, c+i), reduce_power(p, d+j))
            factor = (-1)**j * comb(a, i) * comb(b, j)
            for k, v in change[lower].items():
                row[k] -= factor*v
        change[a, b, c, d] = {k: v for k, v in row.items() if v}
    return change


def character_polys(p, h, extra):
    # Interpolate (p-1) zeta^u in the powers of the Teichmueller label
    # of u. For p=2,3 the nonzero labels lift to 1 and (for p=3) -1.
    factors = [ [(0, p-1)] ]
    for j in range(1, p):
        row = []
        for k in range(1, p):
            value = sum((1 if a == 1 else -1)**j * comb(a,k)
                        for a in range(1, p))
            if value:
                row.append((k*h, value))
        factors.append(row)
    # Four reversed pairings and, for the second form, one diagonal pairing.
    matrix = {}
    for a,b,c,d,e in product(range(p), repeat=5):
        if not extra and e:
            continue
        i = (a,b,reduce_power(p,c+e),d)
        j = (d,c,reduce_power(p,b+e),a)
        row = matrix.setdefault((i,j), defaultdict(int))
        terms = {0:1}
        for m in a,b,c,d,e:
            new = defaultdict(int)
            for k,v in terms.items():
                for shift,coeff in factors[m]:
                    new[k+shift] += v*coeff
            terms = new
        for k,v in terms.items():
            row[k] += v
    return matrix


def valuation_and_unit(poly, p, h):
    # Phi_p(1+pi^h) is Eisenstein; reduce exactly to degree < (p-1)*h.
    ram = (p-1)*h
    a = defaultdict(int, poly)
    shift = max(0,-min(a,default=0))
    a = defaultdict(int,{k+shift:v for k,v in a.items()})
    for k in range(max(a,default=0),ram-1,-1):
        v = a.pop(k,0)
        if v:
            for j in range(p-1):
                a[k-ram+j*h] -= v*comb(p,j+1)
    values = []
    for k,v in a.items():
        if not v:
            continue
        # p/pi^ram reduces to -1.
        while v % p == 0:
            k += ram
            v = -v//p
        values.append((k-shift, v%p))
    return min(values,default=(10**9,0))


def check(p, extra):
    t = (1,2,p+1,2*p+1)
    S = (p-1)*sum(t)
    h = 2*S+1
    small, mid, high = h-(2*p+2), h-(p+3), h-4
    assert 2*h-2*S > h
    indices = list(product(range(p),repeat=4))
    linear = [I for I in indices if sum(I)==1]
    linear.reverse()
    change = inverse_basis(p,indices)
    def cost(I,J):
        return sum(I[:2])-sum(J[:2])-sum(a*b for a,b in zip(t,J))
    matrix = defaultdict(lambda: defaultdict(int))
    for (I,K), poly in character_polys(p,h,extra).items():
        for J,a in change[I].items():
            for L,b in change[K].items():
                delta = cost(I,J)+cost(K,L)
                row = matrix[J,L]
                for k,v in poly.items():
                    row[k+delta] += a*b*v
    # All generators are integral. Verify the linear approximation, including
    # the error bound, against the exact character matrix.
    for row in matrix.values():
        assert valuation_and_unit(row,p,h)[0] >= 0
    for i,J in enumerate(linear):
        for L in indices:
            error = matrix[J,L].copy()
            if L == linear[3-i] or (extra and i==2 and L==linear[2]):
                error[h-t[i]-t[L.index(1)]] -= (p-1)**5
            assert valuation_and_unit(error,p,h)[0] >= 2*h-2*S
    # Row 2 minus pi^(p-1) times row 3 isolates the final generator.
    if extra:
        for L in indices:
            row = matrix[linear[1],L]
            for k,v in matrix[linear[2],L].items():
                row[k+p-1] -= v
    weights, pivots = [], []
    for J in linear:
        vals = [valuation_and_unit(matrix[J,L],p,h)[0] for L in indices]
        d = min(vals)
        assert vals.count(d)==1
        pivots.append(indices[vals.index(d)])
        weights.append(d)
    assert set(pivots)==set(linear)
    expected = [small]*3+[high] if extra else [small]*2+[mid]*2
    assert sorted(weights)==expected
    # Relations on the special fibre give z1^p=-z3, z2^p=z4.
    # All products of the normalized generators have distinct leading
    # monomials in the two-variable truncated polynomial ring.
    monomials = set()
    for powers in indices:
        exponent = [sum(a*J[i] for a,J in zip(powers,pivots)) for i in range(4)]
        monomials.add((exponent[0]+p*exponent[2],exponent[1]+p*exponent[3]))
    assert len(monomials)==p**4
    assert all(factorial(i)%p for i in range(p))
    print(f'p={p}, h={h}, A{1+extra}, {p**4} combinations, '
          f'weights {expected}, sum {sum(weights)}, error at least {2*h-2*S}')
    return sum(weights)

for prime in 2,3:
    assert check(prime,False)==check(prime,True)
