"""Exact small tests for Theorem 12.5. Standard library, assertions enabled."""
from fractions import Fraction as Q
from itertools import combinations, product
from functools import reduce, lru_cache
from operator import or_

@lru_cache(None)
def solve(A):
    # Vertex on the positive support. Solve the tight rows with RHS one.
    n = len(A)
    R = [[Q(v) for v in row]+[Q(1)] for row in A]
    for k in range(n):
        i = next((i for i in range(k,n) if R[i][k]),None)
        if i is None:
            return None
        R[i], R[k] = R[k], R[i]
        R[k] = [v/R[k][k] for v in R[k]]
        for j in range(n):
            if j != k:
                R[j] = [u-v*R[j][k] for u,v in zip(R[j],R[k])]
    return tuple(row[-1] for row in R)

def optimum(rows, cover):
    candidates = []
    for k in range(1,min(len(rows),len(rows[0]))+1):
        for support in combinations(range(len(rows[0])),k):
            a = tuple(tuple(row[i] for i in support) for row in rows)
            for active in combinations(a,k):
                w = solve(active)
                if not w or min(w) <= 0:
                    continue
                z = [sum(x*y for x,y in zip(row,w)) for row in a]
                if (min(z)>=1 if cover else max(z)<=1):
                    candidates.append(sum(w))
    return (min if cover else max)(candidates)

for n in range(1,5):
    all_bits = (1<<n)-1
    count = gap = 0
    for code in range(1,1<<all_bits):
        facets = [x+1 for x in range(all_bits) if code>>x & 1]
        if reduce(or_,facets)!=all_bits or any(a!=b and a&b==a for a in facets for b in facets):
            continue
        count += 1
        rank = [max((s&f).bit_count() for f in facets) for s in range(all_bits+1)]
        p = [2*s.bit_count()-4*v for s,v in enumerate(rank)]
        sets = {sum(1<<i for i in range(n) if p[1<<i]-p[x]==2*(x^(1<<i)).bit_count()) for x in range(all_bits+1)}
        assert sets=={s for s in range(all_bits+1) if rank[s]==s.bit_count()}
        tau = next(k for k in range(1,n+1) if any(reduce(or_,a)==all_bits for a in combinations(facets,k)))
        rows = tuple(tuple((f>>i)&1 for f in facets) for i in range(n))
        frac = optimum(rows,True)
        assert frac==optimum(tuple(zip(*rows)),False) and frac<=tau
        gap += frac<tau
        if n==3 and facets==[3,5,6]:
            assert tau==2 and frac==Q(3,2)
    print(n,count,'complexes,',gap,'strict fractional savings')
for n in (1,2,3):
    words=list(product(range(3),repeat=n))
    boxes=[sum(1<<k for k,w in enumerate(words) if all(x!=y for x,y in zip(w,u))) for u in words]
    k=next(k for k in range(1,len(words)+1) if any(reduce(or_,selection)==(1<<len(words))-1 for selection in combinations(boxes,k)))
    assert k==[2,3,5][n-1]
    print('triangle length',n,'minimum messages',k,'fractional value',Q(3,2)**n)
