from itertools import product
from math import comb

def rank_mod(rows,p):
    piv={}
    for r in rows:
        for i,x in enumerate(r):
            if not x: continue
            if i in piv:
                r[:]=[(a-x*b)%p for a,b in zip(r,piv[i])]
            else:
                piv[i]=[a*pow(x,-1,p)%p for a in r]
                break
    return len(piv)

def rank_formula(p,d):
    if d<0: return 0
    if d<p: return comb(d+2,2)
    if d>2*p-2: return p*p
    e=2*p-2-d
    return p*p-comb(e+2,2)+min(p+1,2*e+1)

def hilbert(p):
    points=[t for t in product(range(p), repeat=3)
            if any(t) and next(i for i in t if i)==1 and sum(x*x for x in t)%p]
    assert len(points)==p*p
    r=[]
    for d in range(2*p):
        rows=([pow(x,i,p)*pow(y,j,p)*pow(z,d-i-j,p)%p for x,y,z in points]
            for i in range(d+1) for j in range(d-i+1))
        rank=rank_mod(rows,p)
        assert rank==rank_formula(p,d),(p,d,rank)
        r.append(rank)
    h=[rank_formula(p,d)-rank_formula(p,d-p-1) for d in range(3*p+2)]
    assert sum(h)==p*p*(p+1)
    assert h[3*p-3]>0 and not any(h[3*p-2:])
    print("p =",p, "ranks",r,"Hilbert",h[:3*p-2],"length",sum(h))

def lagrangians(p):
    q=p*p
    def add(x,y): return (x%p+y%p)%p+p*((x//p+y//p)%p)
    def neg(x): return (-x%p)%p+p*((-(x//p))%p)
    def sub(x,y): return add(x,neg(y))
    def conj(x): return x%p+p*((-(x//p))%p)
    def mul(x,y):
        a,b,c,d=x%p,x//p,y%p,y//p
        return (a*c-b*d)%p+p*((a*d+b*c)%p)
    def norm(x): return mul(x,conj(x))
    def inv(x): return mul(conj(x),pow(norm(x),-1,p))
    counts=[0,0]
    matrices=set()
    for i in range(3):
        for j in range(i+1,4):
            free=[(r,k) for r,pivot in enumerate([i,j]) for k in range(pivot+1,4) if k!=j]
            for v in product(range(p),repeat=len(free)):
                u=[[0]*4 for _ in range(2)]
                u[0][i]=u[1][j]=1
                for (r,k),val in zip(free,v): u[r][k]=val
                if sum(u[0][k]*u[1][k+1]-u[0][k+1]*u[1][k] for k in (0,2))%p: continue
                a,b,c,d=[row[k]+p*row[k+1] for k in (0,2) for row in u]
                det=sub(mul(a,d),mul(b,c))
                counts[bool(det)]+=1
                if not det:
                    assert a and norm(mul(c,inv(a)))==p-1
                    continue
                def entry(x,y,t,z):
                    return mul(sub(mul(conj(x),t),mul(conj(y),z)),inv(det))
                A=entry(a,b,d,c)
                B=entry(b,a,a,b)
                C=entry(c,d,d,c)
                D=entry(d,c,a,b)
                assert B==C and add(norm(A),norm(B))==1 and add(norm(D),norm(B))==1
                assert add(mul(A,conj(B)),mul(B,conj(D)))==0
                matrices.add((A,B,D))
    assert counts==[p+1,p*p*(p+1)] and len(matrices)==counts[1]
    print("p =",p,"scalar lines",counts[0],"other planes",counts[1],"distinct matrices",len(matrices))
    if p==3:
        with open(__file__.replace('conic.py','tables.txt')) as f:
            assert [int(x) for x in f.read().split()]==sorted(a+q*b+q*q*d for a,b,d in matrices)

if __name__=="__main__":
    for p in (3,7,11):
        lagrangians(p)
        hilbert(p)

