"""Independent finite linear algebra checks for C.11 and H.4.

For s <= p-1, R/(zeta_p-1)^s is F_p[t]/t^s. Split each coordinate
into s digits. The observation kernel is graded, so the image under
t^j has dimension given by the sum of the surviving digit dimensions.
"""
from itertools import combinations, product
from functools import lru_cache
from math import prod


def rank(rows, p):
    basis = {}
    for row in rows:
        v = list(row)
        for i, a in enumerate(v):
            if not a:
                continue
            if i not in basis:
                basis[i] = [b * pow(a, -1, p) % p for b in v]
                break
            v[:] = [(b - a*c) % p for b, c in zip(v, basis[i])]
    return len(basis)


def grid(p, d, s, w):
    assert s <= p-1
    pts = list(product(range(p), repeat=d))
    N = len(pts)
    wt = [w(d*(p-1)-sum(x)) for x in pts]
    rows = [[[prod(z**b for z,b in zip(x,a)) % p
              for a in pts if w(sum(a)) <= j] for x in pts] for j in range(s)]

    @lru_cache(None)
    def kernel(j, observed):
        return len(rows[j][0]) - rank((rows[j][i] for i in observed), p)

    order = sorted(range(N), key=lambda i:sum(pts[i]))
    for q in product(range(s+1), repeat=N):
        sorted_q = sorted(q)
        for j in range(s):
            actual = kernel(j, tuple(i for i,v in enumerate(q) if v > j))
            upper = sum(max(v,m) <= j for v,m in zip(sorted_q,wt))
            lower = max(0,len(rows[j][0])-sum(v > j for v in q))
            assert lower <= actual <= upper
            if [q[i] for i in order] == sorted_q[::-1]:
                assert actual == lower
            if list(q) == sorted_q:
                assert actual == upper
    print('p,d,s =', p,d,s,'weights', [w(i) for i in range(d*(p-1)+1)],
          'placements', (s+1)**N)


def branches(p):
    plane = [(x,y,1) for x,y in product(range(p),repeat=2)]
    plane += [(x,1,0) for x in range(p)] + [(1,0,0)]
    U = [v for v in plane if (v[0]*v[2]-v[1]**2)%p]
    def row(v,d):
        x,y,z = v
        return [(x**a*y**b*z**(d-a-b))%p
                for a in range(d+1) for b in range(d+1-a)]
    rows = {v:row(v,p) for v in U}
    n = rank(rows.values(),p)
    assert n == p*p - p*(p-1)//2 + min(p+1,2*p-3)
    def fails(E):
        return rank((rows[v] for v in U if v not in E),p)<n
    if p<=5:
        failures = [set(E) for E in combinations(U,p-2) if fails(E)]
    else:
        failures = []
    counts = [0,0,0]
    for L in plane:
        line = [v for v in U if sum(a*b for a,b in zip(v,L))%p==0]
        kind = p+1-len(line)
        for E in combinations(line,p-2):
            if fails(E):
                counts[kind]+=1
                if p==5:
                    failures.remove(set(E))
                if p>=7:
                    assert kind == 2
            else:
                assert kind != 2
    if p==5:
        assert not failures
    print('p =',p,'rank',n,'failing line/set pairs (external, tangent, secant)',counts)


grid(3,2,2,lambda m:m)
grid(3,2,2,lambda m:(m+1)//2)
grid(3,2,2,lambda m:int(m>0))
grid(5,1,4,lambda m:(m+1)//2)
for prime in [3,5,7]:
    branches(prime)
