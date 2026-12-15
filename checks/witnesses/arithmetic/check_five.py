"""Exact checks of the proposed sharp fifth Smith weight. Python 3.11+."""
from check_four import Field, saturate, ideal_layers, upper
from check_minors import minor
from itertools import combinations_with_replacement
from collections import Counter
from random import Random

def parameters(p, tau, d):
    a,B,C,L,E = tau[:5]
    _,b,c,D = d[:4]
    M = (p-1)*a+B
    g,h = C-B,L-C
    rho = max(0,C-b,c-M)
    s = max(max(0,C-b)+max(0,L-c),D-M)
    t = max(0,L-c)
    while True:
        r = max(rho,L-b-t)
        if D<=p*b+g+t or (p*r<=g and D<=p*(c-r)+g+t):
            break
        t += 1
    ell = min(L,B+p*s,C+p*t)
    return M,g,h,rho,s,t,r,ell

def bound(p,tau,d):
    return p*d[3]+tau[4]-parameters(p,tau,d)[-1]

def build(k,tau,d):
    """Rows are triples (destination, valuation, coefficient) before collecting."""
    p = k.p
    a,B,C,L,E = tau
    _,b,c,D,G = d
    M,g,h,rho,s,t,r,ell = parameters(p,tau,d)
    N = E-ell
    neg = k.neg[1]
    X = [(1,B-a,1)]
    V = []
    if ell==L:
        W = [(4,N,1)]
        if D<=p*c+h:
            kind = "chain"
            Y = [(2,g,1)]
            Z = [(3,h,1)]
        else:
            kind = "fourth"
            X += [(2,B-a+rho,1)]
            Y = [(2,g,1),(2,p*rho,neg)]
            Z = [(2,0,1),(3,L-B-p*rho,1)]
    elif ell==C+p*t:
        W = [(3,0,1),(4,N,1)]
        Z = [(2,(p-1)*t,1),(2,h-t,neg)]
        if D<=p*b+g+t:
            kind = "third-direct"
            Y = [(2,g,1),(3,g+t,1)]
        else:
            kind = "third-indirect"
            X += [(2,B-a+r,1)]
            Z += [(2,g-p*r,1),(3,g+t-p*r,1)]
            Y = [(2,p*r+(p-1)*t,neg),(2,p*r+h-t,1)]
    else:
        W = [(3,0,1),(4,N,1)]
        X += [(3,B-a+s,1)]
        if s>=L-b:
            kind = "second-direct"
            Y = [(2,g,1),(3,p*s,neg)]
            Z = [(2,0,1),(3,h,1)]
        else:
            kind = "second-indirect"
            r,t = rho,s-rho
            assert p*r<=g
            X += [(2,B-a+r,1)]
            Y = [(2,g,1),(3,g+t,1),(3,p*r+h,neg)]
            Z = [(3,h,1),(3,p*t,neg)]
            if p*r<g:
                Y += [(2,p*r,neg),(3,p*r+t,neg)]
                Z += [(2,0,1),(3,t,1)]
    F = [X,Y,Z,W,V]
    for i,terms in enumerate(F):
        for j,v,x in terms:
            assert v>=0 and p*d[i]+v>=d[j], (kind,p,tau,d,F)
    return kind,F

def endpoints():
    examples = {}
    for p in (2,3,5):
        k = Field(p)
        counts = Counter()
        rng = Random(p)
        for _ in range(5000):
            a,B,C,L,E = tau = tuple(sorted(rng.randint(1,22) for i in range(5)))
            b = rng.randint(B,(p-1)*a+B)
            c = rng.choice([max(b,C),rng.randint(max(b,C),p*b+C-B)])
            D = rng.choice([max(c,L),rng.randint(max(c,L),upper(p,tau[:4],b,c)),upper(p,tau[:4],b,c)])
            d = (a,b,c,D)
            for G in {max(D,E),bound(p,tau,d)}:
                kind,F = build(k,tau,d+(G,))
                actual = saturate(k,F,d+(G,),E+1)
                assert actual==tau, (kind,p,tau,d,G,parameters(p,tau,d),F,actual)
                counts[kind] += 1
                if p==2 and G==bound(p,tau,d) and (kind not in examples or G<examples[kind][1][-1]):
                    examples[kind] = (tau,d+(G,),F)
        print("endpoint checks",p,dict(counts),flush=True)
    for kind,(tau,d,F) in examples.items():
        L = tau[-1]+1
        actual = ideal_layers(Field(2),F,d,L)
        expect = tuple(2**sum(t>j for t in tau) for j in range(L))
        assert actual==expect
        print("full digit check",kind,tau,d,actual,flush=True)

def beyond():
    p = 2
    for a,B,C,L in combinations_with_replacement(range(1,13),4):
        tau = a,B,C,L,L
        for b in range(B,(p-1)*a+B+1):
            for c in range(max(b,C),p*b+C-B+1):
                for D in range(max(L,c,p*b+C-B+1),upper(p,tau[:4],b,c)+1):
                    d = a,b,c,D
                    G = bound(p,tau,d)
                    if G>=L+p*D-C:
                        continue
                    diag,_ = minor(p,tau,d+(G+1,))
                    if diag[-1]>G:
                        print("passes minors, fails fifth",p,tau,d+(G+1,),diag[-1],G,flush=True)
                        return

def random_inputs():
    rng = Random(16122026)
    for p in (2,3,5):
        k = Field(p)
        counts = Counter()
        for _ in range(1300):
            n = rng.choice([5,6,7])
            d = tuple(sorted(rng.randint(1,13) for _ in range(n)))
            if n==5: d = d[:-1]+(p*d[-2]+rng.randint(0,5),)
            F = [[] for _ in d]
            for i in range(n):
                for j in range(n):
                    e = max(0,d[j]-p*d[i])+rng.randrange(5)
                    if rng.randrange(3): F[i].append((j,e,rng.randrange(1,k.q)))
                    if rng.randrange(5)==0: F[i].append((j,e+1,rng.randrange(1,k.q)))
            tau = saturate(k,F,d,d[-1]+1)
            assert d[4]<=bound(p,tau,d),(p,tau,d,parameters(p,tau,d),F)
            counts[n]+=1
        print("random matrices",p,dict(counts),flush=True)

if __name__=='__main__':
    beyond()
    endpoints()
    random_inputs()
