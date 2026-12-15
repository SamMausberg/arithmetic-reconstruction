"""Enumerate by real projection and a symmetric form, without listing all subspaces."""
from itertools import combinations,product
from collections import Counter
from math import prod

def echelon(rows,p):
    out={}
    for r in rows:
        r=list(r)
        for k in sorted(out):
            v=r[k]
            if v: r=[(x-v*y)%p for x,y in zip(r,out[k])]
        if not any(r): continue
        i=next(j for j,v in enumerate(r) if v)
        s=pow(r[i],-1,p)
        r=[(x*s)%p for x in r]
        for k,row in out.items():
            if row[i]: out[k]=[(x-row[i]*y)%p for x,y in zip(row,r)]
        out[i]=r
    return tuple(tuple(out[k]) for k in sorted(out))

def projection(n,p):
    for r in range(n+1):
        for piv in combinations(range(n),r):
            other=[j for j in range(n) if j not in piv]
            entries=[(i,j) for i in range(r) for j in other if j>piv[i]]
            for vals in product(range(p),repeat=len(entries)):
                U=[[int(j==t) for j in range(n)] for t in piv]
                for (i,j),v in zip(entries,vals): U[i][j]=v
                K=[]
                for j in other:
                    v=[0]*n
                    v[j]=1
                    for i,k in enumerate(piv): v[k]=(-U[i][j])%p
                    K.append([0]*n+v)
                yield piv,U,K

def planes(n,p):
    for piv,U,K in projection(n,p):
        r=len(piv)
        for vals in product(range(p),repeat=r*(r+1)//2):
            rows=[v+[0]*n for v in U]
            z=iter(vals)
            for i in range(r):
                for j in range(i,r):
                    rows[i][n+piv[j]]=rows[j][n+piv[i]]=next(z)
            yield rows+K

def isotropic_count(n,r,p):
    # Extend an isotropic flag by a line in each successive quotient.
    num=prod((p**d-(-1)**d)*(p**(d-1)-(-1)**(d-1)) for d in range(n,n-2*r,-2))
    den=prod(p**(2*i)-1 for i in range(1,r+1))
    assert num%den==0
    return num//den

def check(n,p):
    delta=next(x for x in range(2,p) if pow(x,(p-1)//2,p)==p-1)
    T=[]
    for d in range(n+1):
        T.append(prod(p**j+1 for j in range(1,d+1))-sum(isotropic_count(d,r,p)*T[d-2*r] for r in range(1,d//2+1)))
    spans=Counter()
    for L in planes(n,p):
        iL=[[delta*x%p for x in v[n:]]+v[:n] for v in L]
        span=echelon(L+iL,p)
        assert len(span)%2==0
        spans[span]+=1
    obs=Counter((n-len(k)//2,v) for k,v in spans.items())
    assert obs=={(r,T[n-2*r]):isotropic_count(n,r,p) for r in range(n//2+1)}
    print("p",p,"dimension",n,"total",sum(spans.values()),"support",len(spans))
    for (r,t),a in sorted(obs.items()):
        print("  r",r,"points",a,"multiplicity",t)
if __name__=="__main__":
    for p,n in [(3,2),(3,3),(3,4),(5,2),(5,3),(7,2)]: check(n,p)

