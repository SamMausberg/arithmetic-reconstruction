"""Check the product calculation in XIX using explicit matrices and finite subspaces."""
from itertools import product, combinations_with_replacement
from pathlib import Path
from collections import Counter
import runpy

src = runpy.run_path(str(Path(__file__).resolve().parents[1]/"16"/"strata.py"))
planes, echelon=src["planes"],src["echelon"]

def interpolation(p):
    delta=next(i for i in range(2,p) if pow(i,(p-1)//2,p)!=1)
    q=p*p
    def mult(x,y):
        a,b=x
        c,d=y
        return ((a*c+delta*b*d)%q,(a*d+b*c)%q)
    def power(x,r):
        z=(1,0)
        for _ in range(r):
            z=mult(x,z)
        return z
    pairs=list(product(range(p),repeat=2))
    lifts={v:power(v,q) for v in pairs}
    for z in lifts.values():
        assert power(z,q)==z
    inv=pow(p-1,-1,q)
    def coeff(r,x):
        if r==0:
            return int(x==0)
        if x==0:
            return -int(r==p-1)
        return inv*pow(lifts[x,0][0],p-1-r,q)%q
    inverse=[[coeff(u,x)*coeff(v,y)%q for x,y in pairs] for u,v in pairs]
    piv={}
    smith=[]
    for j in range(q):
        values=[power(lifts[x],j) for x in pairs]
        c=[(sum(t*a for t,(a,b) in zip(row,values))%q,
            sum(t*b for t,(a,b) in zip(row,values))%q) for row in inverse]
        floor=min(j-u-v for (u,v),(a,b) in zip(pairs,c) if (a%p or b%p))
        assert floor>=0
        assert all(j-u-v+q-1>floor for u,v in pairs)
        smith.append(floor)
        vec=[(a%p,b%p) if j-u-v==floor else (0,0) for (u,v),(a,b) in zip(pairs,c)]
        for k,w in piv.items():
            scaled=[mult(vec[k],t) for t in w]
            vec=[((a-x)%p,(b-y)%p) for (a,b),(x,y) in zip(vec,scaled)]
        k=next(k for k,x in enumerate(vec) if x!=(0,0))
        inv0=power(vec[k],q-2)
        piv[k]=[(a%p,b%p) for a,b in (mult(inv0,t) for t in vec)]
    assert len(piv)==q
    assert Counter(smith)==Counter({i*(p-1):p for i in range(p)})
    print("two variables",p,"pivots",len(piv),"Smith",sorted(Counter(smith).items()))

def subspaces(p,d):
    delta=next(i for i in range(2,p) if pow(i,(p-1)//2,p)!=1)
    def rot(v):
        return tuple(delta*t%p for t in v[d:])+tuple(v[:d])
    def W(L):
        L=echelon(L,p)
        J=sorted(set(echelon([rot(x) for x in L],p)))
        # Compute the kernel of the map L -> ambient / (eta L).
        def residue(v):
            for w in J:
                j=next(i for i,x in enumerate(w) if x)
                v=[(x-v[j]*y)%p for x,y in zip(v,w)]
            return tuple(v)
        n=2*d
        return tuple(t[n:] for t in echelon([residue(v)+v for v in L],p) if not any(t[:n]))
    rows=[tuple(map(tuple,L)) for L in planes(d,p)]
    parts={L:W(L) for L in rows}
    sol=Counter()
    for L,M in combinations_with_replacement(rows,2):
        U=echelon(L+M,p)
        A,B=parts[L],parts[M]
        C=echelon(A+B,p)
        i=2*d-len(U)
        b=(len(W(U))-len(C))//2
        assert b>=0 and i+b==d+(len(A)+len(B))//2-len(C)
        sol[i,b]+=1
    print("Lagrangian pairs",p,d,len(rows),sum(sol.values()),"profiles",sorted(sol))

def operators(p,d):
    basis=list(product(range(p),repeat=d))
    address={v:i for i,v in enumerate(basis)}
    n=len(basis)
    def mul(A,B):
        return {j:(A[i][0],a*A[i][1]%p) for j,(i,a) in B.items() if i in A}
    def op(alpha,derivative):
        out={}
        for j,x in enumerate(basis):
            if sum(alpha)%2 and sum(x)%2:
                continue
            y=tuple(v+(-1 if derivative else 1)*a for v,a in zip(x,alpha))
            if y not in address:
                continue
            c=1
            if derivative:
                for v,a in zip(x,alpha):
                    for i in range(a):
                        c=c*(v-i)%p
            out[j]=(address[y],c)
        return out
    def insert(piv,A):
        row={i*n+j:c for j,(i,c) in A.items()}
        while row:
            k=min(row)
            if k not in piv:
                inv=pow(row[k],-1,p)
                piv[k]={i:c*inv%p for i,c in row.items()}
                return True
            t=row[k]
            for j,c in piv[k].items():
                v=(row.get(j,0)-c*t)%p
                if v:row[j]=v
                else:row.pop(j,None)
        return False
    X=[op(a,False) for a in basis]
    Y=[op(a,True) for a in basis]
    dual={}
    for a in X+Y:
        insert(dual,a)
    assert 2*n-len(dual)==1
    span={}
    todo=[]
    for a in X:
        for b in Y:
            ab=mul(a,b)
            if insert(span,ab):
                todo.append(ab)
    single=len(span)
    gens=[A for seq in (X,Y) for a,A in zip(basis,seq) if 1<=sum(a)<=2]
    while todo:
        B=todo.pop()
        for g in gens:
            C=mul(g,B)
            if insert(span,C):
                todo.append(C)
    soc=sum(not any(i in f for f in X[1:]) for i in range(n))
    assert soc==d+1
    assert single==n*((n+1)//2) and len(span)==n*n-(n*n-1)//4
    print("invariant lattice",p,d,"intersection",2*n-len(dual),"product",single,"generated",len(span),"socle",soc)

for p in (3,5,7):
    interpolation(p)
for p,d in ((3,1),(3,2),(5,2)):
    subspaces(p,d)
for p,d in ((3,1),(5,1),(3,2),(5,2),(3,3)):
    operators(p,d)

