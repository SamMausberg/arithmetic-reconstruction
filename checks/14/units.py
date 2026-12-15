from math import comb
from itertools import product

def valuation(n,p):
    assert n!=0
    i=0
    while n%p==0:
        n//=p
        i+=1
    return i

def eisenstein(p):
    # Coordinates in Z[pi] with ((1+pi)^p-1)/pi=0.
    def reduce(f):
        f=f+[0]*max(0,p-1-len(f))
        while len(f)>=p:
            c=f.pop()
            for i in range(p-1): f[len(f)-p+1+i]-=c*comb(p,i+1)
        return tuple(f)
    def mul(f,g):
        a=[0]*(len(f)+len(g)-1)
        for i,j in product(range(len(f)),range(len(g))): a[i+j]+=f[i]*g[j]
        return reduce(a)
    def val(f):
        return min([i+(p-1)*valuation(c,p) for i,c in enumerate(f) if c]+[10**5])
    z=reduce([1,1]); w=reduce([1])
    roots=[]
    for _ in range(p):
        roots.append(w)
        w=mul(z,w)
    assert w==roots[0]
    differences=[tuple(x-y for x,y in zip(r,roots[0])) for r in roots]
    for i in range(1,p):
        assert val(differences[i])==1 and differences[i][1]%p==i
    det=w
    for i in range(p):
        for j in range(i):
            f=tuple(x-y for x,y in zip(roots[i],roots[j]))
            assert val(f)==1
            det=mul(det,f)
    assert val(det)==sum(range(p))
    return val(det)

for p in (2,3,5,7):
    a=2 if p==2 else 1
    for n in (1,2,3):
        b=a+n
        roots=[x for x in range(1,p**b) if pow(x,p**n,p**b)==1]
        assert len(roots)==p**n*(2 if p==2 else 1)
        assert {x%p**a for x in roots}==({1,3} if p==2 else {1})
        assert not any(pow(x,p**n,p**b)==1+p**(b-1) for x in range(p**b))
        for m in range(b,b+4):
            assert (pow(1+p**(m-n),p**n,p**(m+1))-1)%(p**m)==0
            assert pow(1+p**(m-n),p**n,p**(m+1))!=1
    print("prime",p,"passed thresholds n=1,2,3 and four precisions each")
for p in (3,5,7,11):
    print("prime",p,"Vandermonde valuation",eisenstein(p))
