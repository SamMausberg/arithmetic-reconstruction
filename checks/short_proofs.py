"""Finite cross-checks of the arguments in I, IV, VI, VIII, XIII and XIV."""
from itertools import product
from math import comb, gcd, prod

def prime(n):
    return n >= 2 and all(n % j for j in range(2,n))

def power(q,n):
    s = 1
    while s*q <= n:
        s *= q
    return s

def leading(p,n):
    u = 1
    while n % p == 0:
        u *= p
        n //= p
    return u

def substitutions():
    new = 0
    for q in range(2,26):
        p = next(l for l in range(2,q+1) if q % l == 0)
        if power(p,q) != q:
            continue
        for d in range(2,35):
            s = power(q,d-1)
            exps = list(range(s+q-1,d,q-1))
            if not all(leading(p,n) < min(q,d-n) for n in exps):
                continue
            new += d > min(2*s,s+q-1)
            pivots = []
            for n in exps:
                row = [comb(n,j-n)%p if n<j<2*n else 0 for j in range(d)]
                pivots.append(next(i for i,x in enumerate(row) if x))
            assert pivots == sorted(set(pivots))
            need = [power(l,d) for l in range(2,d+1) if prime(l) and power(l,d)*(s+1)>d]
            extra = q>2 and d<=2*s
            count = len(need)
            cost = (s+1)*sum(need)+(min(2*s+1,s*min(need)) if extra else 0)
            split = [0]
            for mask in range(1,1<<(count+int(extra))):
                bmask = mask & ((1<<count)-1)
                degree = prod(b for j,b in enumerate(need) if bmask>>j & 1)
                best = degree * (2*s+1 if mask!=bmask else s+1)
                subset = (mask-1) & mask
                while subset:
                    best = min(best,split[subset]+split[mask^subset])
                    subset = (subset-1)&mask
                split.append(best)
            assert split[-1] == cost
    print("I: substitution pivots and covering costs, q <= 25 and d <= 34,", new, "additional cases")

def jets():
    count = 0
    for p,n in [(3,6),(3,8),(3,10),(5,9),(7,10)]:
        exps = [j for j in range(2,n) if (j-1)%(p-1)==0]
        for cs in product(range(p), repeat=len(exps)):
            h = [0,1]+[0]*(n-2)
            for j,c in zip(exps,cs):
                h[j] = c
            passes = all(((h[j//2] if j%2==0 else 0) -
                          sum(h[i]*h[j-i] for i in range(j+1)))%p==0 for j in range(n))
            assert passes == (not any(h[2:n-1]))
            count += 1
    print("IV: checked H(t^2)=H(t)^2 on",count,"scalar-compatible expansions")

def classes():
    for m in range(1,81):
        for s in range(1,41):
            old = {x for x in range(m) if (s*x)%gcd(m,2*s)==0}
            two = leading(2,s)
            new = {(2*a+t)%m for a in range(m) for t in range(m) if two*t%m==0}
            assert old == new
    print("VI: 3200 cyclic group and number-of-points tests")

def fano():
    def dot(x,y):
        return bin(x&y).count("1")%2
    pts = range(1,8)
    planes = [frozenset(x for x in pts if not dot(x,j)) for j in pts]
    matrices = []
    for a,b,c in product(pts,repeat=3):
        cols = (a,b,c)
        images = [0]
        for y in cols:
            images += [x^y for x in images]
        if len(set(images))==8:
            matrices.append(images)
    assert len(matrices)==168
    for g in matrices:
        assert sum(x==g[x] for x in pts)==sum(frozenset(g[x] for x in h)==h for h in planes)
    for h in planes:
        stabilizer = [g for g in matrices if frozenset(g[x] for x in h)==h]
        assert len(stabilizer)==24 and all(any(g[x]!=x for g in stabilizer) for x in pts)
    print("VIII: 168 character comparisons, 7 plane stabilizers, no fixed points")

def graphs():
    for p in [2,3,5,7,11]:
        for m in range(1,5):
            q = p**m
            assert sum(gcd(x,q) for x in range(1,q)) == m*(q-q//p)
    print("XIII-XIV: 20 sums of cyclotomic contacts")

if __name__ == "__main__":
    substitutions()
    jets()
    classes()
    fano()
    graphs()

