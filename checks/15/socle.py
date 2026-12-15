"""Compute the socle directly on projective evaluations, without using a resolution."""
from itertools import product
from math import comb

def reduced(rows,p):
    pivots={}
    for w in rows:
        w=w.copy()
        for j,a in enumerate(w):
            if a==0:
                continue
            if j not in pivots:
                pivots[j]=[x*pow(a,-1,p)%p for x in w]
                break
            v=pivots[j]
            for i in range(j,len(w)):
                w[i]=(w[i]-a*v[i])%p
    return list(pivots.values())

def test(p):
    delta=next(x for x in range(1,p) if pow(x,(p-1)//2,p)==p-1)
    pts=[a for a in product(range(p),repeat=3) if next((x for x in a if x),0)==1
         and (a[0]**2-delta*(a[1]**2+a[2]**2))%p]
    n=len(pts)
    assert n==p*p
    g=[(u**(p+1)-delta*(v**(p+1)+w**(p+1)))%p for u,v,w in pts]
    assert all(g)
    def times(a,b):
        return [x*y%p for x,y in zip(a,b)]
    coords=list(zip(*pts))
    H=[[[1]*n]]
    for d in range(1,3*p-1):
        H.append(reduced((times(x,v) for x in coords for v in H[-1]),p))
    assert len(H[-1])==n
    def relations(d):
        return [] if d<p+1 else [times(g,v) for v in H[d-p-1]]
    soc=[]
    for d in range(3*p-2):
        rel=relations(d+1)
        block=[[0]*(j*n)+r+[0]*((2-j)*n) for j in range(3) for r in rel]
        vectors=[sum([times(x,v) for x in coords],[]) for v in H[d]]
        rank=len(reduced(block+vectors,p))-len(block)
        dim=len(H[d])-len(relations(d))
        assert 0<=rank<=dim
        soc.extend([d]*(dim-rank))
    assert soc==[2*p,(5*p-3)//2,3*p-3]
    print("p",p,"nonsquare",delta,"socle degrees",*soc)

for p in (3,5,7,11):
    test(p)

