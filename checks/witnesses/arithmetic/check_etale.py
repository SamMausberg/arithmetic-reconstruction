"""Rank five with an etale source and the sharp common height.
Check the constructions by computing closure and the exact inverse valuations.
Python 3.11+, run alongside check_four.py, check_five.py and their dependencies.
"""
from itertools import product, combinations
from collections import Counter
from random import Random
from check_four import Field, saturate, upper
from check_five import parameters, bound


def costs(p,tau,d,etale):
    M,g,h,rho,s,t,r,ell = parameters(p,tau,d)
    a,B,C,L,E = tau[:5]
    _,b,c,D = d[:4]
    if etale and t:
        t = max(0,L-c,D-p*c,D-p*b-g)
        if g%p==0 and rho<=g//p:
            t = min(t,max(0,L-c,D-p*c,L-b-g//p))
        r = g//p
        ell = min(L,B+p*s,C+p*t)
    return M,g,h,rho,s,t,r,ell


def maximum(p,tau,d,etale=True):
    return p*d[3]+tau[4]-costs(p,tau,d,etale)[-1]


def collect(k,terms):
    row = {}
    for j,v,c in terms:
        k.inc(row,(j,v),c)
    return [(j,v,c) for (j,v),c in row.items()]


def build(k,tau,d,etale,w,z):
    p = k.p
    a,B,C,L,E = tau
    _,b,c,D,G = d
    M,g,h,rho,s,t,r,ell = costs(p,tau,d,etale)
    N = E-ell
    neg = k.neg[1]
    X = [(0,0,1),(1,B-a,1)]
    Y = [(1,0,1)]
    W = [(3,0,w),(4,N,1)]
    V = [(4,0,z)]
    if ell==L:
        if D<=p*c+h:
            kind = "chain"
            Y += [(2,g,1)]
            Z = [(2,0,1),(3,h,1)]
        else:
            kind = "fourth"
            if w==1: return None
            X += [(2,B-a+rho,1)]
            Y += [(2,rho,1),(2,g,1),(2,p*rho,neg)]
            Z = [(2,0,1),(3,L-B-p*rho,1)]
    elif ell==C+p*t:
        if w==neg: return None
        Z = [(2,(p-1)*t,w),(2,h-t,neg)]
        if D<=p*b+g+t:
            kind = "third-direct"
            if t and D<=p*c+t:
                Z = [(2,0,1),(3,t,1),(3,h,1),(3,p*t,k.neg[w])]
            Y += [(2,g,1),(3,g+t,1)]
        else:
            kind = "third-indirect"
            X += [(2,B-a+r,1)]
            Z += [(2,g-p*r,1),(3,g+t-p*r,1)]
            Y += [(2,r,1),(2,p*r+(p-1)*t,k.neg[w]),(2,p*r+h-t,1)]
    else:
        X += [(3,B-a+s,1)]
        if s>=L-b:
            kind = "second-direct"
            Y += [(2,g,1),(3,s,1),(3,p*s,k.neg[w])]
            Z = [(2,0,1),(3,h,1)]
        else:
            kind = "second-indirect"
            r,t = rho,s-rho
            assert p*r<g
            X += [(2,B-a+r,1)]
            Y += [(2,r,1),(2,g,1),(2,p*r,neg),
                  (3,s,1),(3,g+t,1),(3,p*r+h,neg),(3,p*r+t,neg)]
            Z = [(2,0,1),(3,t,1),(3,h,1),(3,p*t,k.neg[w])]
    F = [collect(k,row) for row in [X,Y,Z,W,V]]
    for i,terms in enumerate(F):
        for j,v,x in terms:
            assert v>=0 and p*d[i]+v>=d[j], (kind,p,tau,d,F)
    return kind,F


def height(k,F,d):
    """Use adjugate / determinant, evaluated by upper triangular paths."""
    n = len(F)
    P = [[{} for _ in F] for _ in F]
    for i,row in enumerate(F):
        for j,v,c in row:
            assert i<=j
            k.inc(P[i][j],v,c)
    m = sum(min(P[i][i]) for i in range(n))
    def mul(a,b):
        c = {}
        for i,x in a.items():
            for j,y in b.items():
                k.inc(c,i+j,k.mul[x][y])
        return c
    e = 0
    for i in range(n):
        for j in range(i,n):
            num = {}
            for r in range(max(1,j-i)):
                for inner in combinations(range(i+1,j),r):
                    path = (i,)+inner+(j,) if i<j else (i,)
                    u = {0: 1 if len(path)%2 else k.neg[1]}
                    for x,y in zip(path,path[1:]): u = mul(u,P[x][y])
                    for x in range(n):
                        if x not in path: u = mul(u,P[x][x])
                    for v,c in u.items(): k.inc(num,v,c)
            if num:
                valuation = min(num)-m
                e = max(e,-valuation,k.p*d[j]-d[i]-valuation)
    return m,e


def check(k,tau,d,etale):
    p = k.p
    e_star = (p-1)*sum(p**(4-i)*v for i,v in enumerate(tau))
    for w,z in product(range(1,k.q),repeat=2):
        ret = build(k,tau,d,etale,w,z)
        if ret is None: continue
        kind,F = ret
        if saturate(k,F,d,tau[4]+1)!=tau: continue
        m,e = height(k,F,d)
        assert e<=e_star
        assert not etale or m==0, (p,tau,d,F,m)
        if d[4]>maximum(p,tau,d): assert m>0
        return kind,m,e
    raise AssertionError((p,tau,d,etale))


def test():
    k = Field(2)
    for tau,d in [((3,3,4,7,7),(3,6,6,14)),
                  ((4,4,5,8,8),(4,7,8,17))]:
        E = maximum(2,tau,d)
        assert maximum(2,tau,d,False)==E+1
        print("separation",tau,d,E,E+1,check(k,tau,d+(E,),True),
              check(k,tau,d+(E+1,),False),flush=True)
    rng = Random(15122026)
    for p in (2,3,5):
        k = Field(p)
        counts = Counter()
        distinct = 0
        for _ in range(3000):
            a,B,C,L,E = tau = tuple(sorted(rng.randint(1,22) for i in range(5)))
            b = rng.randint(B,(p-1)*a+B)
            c = rng.choice([max(b,C),rng.randint(max(b,C),p*b+C-B)])
            D = rng.choice([max(c,L),rng.randint(max(c,L),upper(p,tau[:4],b,c)),
                            upper(p,tau[:4],b,c),min(upper(p,tau[:4],b,c),
                                                     max(c,L,p*c+rng.randint(0,6)))])
            d = (a,b,c,D)
            assert maximum(p,tau,d,False)==bound(p,tau,d)
            assert maximum(p,tau,d)<=bound(p,tau,d)
            distinct += maximum(p,tau,d)<bound(p,tau,d)
            for etale in [True,False]:
                G = maximum(p,tau,d,etale)
                kind,m,e = check(k,tau,d+(G,),etale)
                counts[(etale,kind)] += 1
            M = (p-1)*a+B
            C0 = p*M+C-B
            D0 = p*C0+L-C
            G0 = p*D0+E-L
            _,_,e = check(k,tau,(a,M,C0,D0,G0),True)
            assert e==(p-1)*sum(p**(4-i)*v for i,v in enumerate(tau))
        print("constructed heights",p,sum(counts.values()),"separations",distinct,
              "maximal chains",3000,dict(counts),flush=True)

if __name__=='__main__':
    test()
