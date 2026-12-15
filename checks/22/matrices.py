"""Small checks for the projected products and rank tests in RG, RI and RB."""
from itertools import product
from collections import Counter
from fractions import Fraction as F
from math import comb

def rank(rows,p):
    a=[list(v) for v in rows]
    r=0
    if not a:return 0
    for j in range(len(a[0])):
        for i in range(r,len(a)):
            if a[i][j]%p:break
        else:continue
        a[i],a[r]=a[r],a[i]
        inv=pow(a[r][j],-1,p)
        for i in range(r+1,len(a)):
            c=a[i][j]*inv%p
            a[i]=[(b-c*d)%p for b,d in zip(a[i],a[r])]
        r+=1
    return r

def fibres():
    count=0
    for d in range(1,6):
        # P and Q can both be the same Vandermonde matrix over F_7.
        for i in range(1,1<<d):
            cols=[j for j in range(d) if i>>j&1]
            for m in range(1,len(cols)+1):
                assert rank([[pow(x,e,7) for x in cols] for e in range(m)],7)==m
        # Test the count on every pair of occupancy vectors through order four.
        if d<=4:
            for l in product(range(d+1),repeat=2*d):
                m=max(k for k in range(d+1) if sum(min(i,j)>=k for i,j in zip(l[:d],l[d:]))>=k)
                assert (d-m)**2<=2*d*d-sum(l)
                count+=1
    print("Paired occupancy vectors",count)

def binrank(A,n):
    basis={}
    for i in range(n):
        v=A>>(n*i)&((1<<n)-1)
        while v:
            j=v.bit_length()
            if j in basis:v^=basis[j]
            else:
                basis[j]=v
                break
    return len(basis)

def exact():
    # Distances by breadth-first expansion from the entire binary rank locus.
    n=4
    dist={m:0 for m in range(1<<16) if binrank(m,n)<=2}
    frontier=list(dist)
    for m in frontier:
        for i in range(16):
            b=m^(1<<i)
            if b not in dist:
                dist[b]=dist[m]+1
                frontier.append(b)
    assert len(frontier)==65536
    mask=(3<<8)|(3<<12)
    a=Counter(dist[m] for m in range(1<<16) if m&mask==0 and binrank(m,n)==n)
    assert max(a)<=3
    print("All order-four binary distances",sorted(Counter(dist.values()).items()))
    print("Invertible with zero lower-left corner",sorted(a.items()))

def walk():
    n=3
    pairs=Counter((1<<i)^(1<<j) for i,j in product(range(n),repeat=2))
    def B(m):
        return F(sum(a*b*(-1)**sum((m>>(n*i)&y).bit_count() for i in range(n) if x>>i&1)
              for x,a in pairs.items() for y,b in pairs.items()),n**4)
    allB=[B(m) for m in range(1<<(n*n))]
    assert all(v>0 for v in allB)
    for e,v in enumerate(allB):
        assert v>=(1-2*F(e.bit_count(),n*n))**4
    for l in range(len(allB)):
        r=binrank(l,n)
        assert all((1<<r)*allB[l^e]>=v for e,v in enumerate(allB))
    print("Binary bilinear walk inequalities for t=1",len(allB)**2)

def interpolation():
    count=0
    # Every integral zero test of degree one at n=3,4 has the claimed support inequality.
    for n,m in [(3,6),(4,4),(4,9)]:
        t=(n-1)//2-1
        for c in product(range(m),repeat=n+1):
            S=[x.bit_count() for x in range(1<<n)
               if (c[0]+sum(c[j+1] for j in range(n) if x>>j&1))%m]
            a=len(S)*sum(comb(n,i) for i in range(t+1))
            if m!=6:
                assert a<=sum(2*j>=n for j in S)*(1<<n)
                if m%2:assert a<=sum(j%2 for j in S)*(1<<n)
            else:
                assert ((1<<n)-1)*2*sum(2*j>=n for j in S)>=sum(2*j<n for j in S)
            count+=1
    print("Composite-modulus linear tests",count)

if __name__=='__main__':
    fibres()
    exact()
    walk()
    interpolation()
