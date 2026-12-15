"""Independent exhaustive small-space comparisons for the two optimization papers."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random
from flag import Spaces, rounds, one_step, shrunk

@lru_cache(None)
def span(vectors):
    out = {0}
    for v in vectors:
        out |= {x ^ v for x in out}
    return tuple(sorted(out-{0}))

@lru_cache(None)
def add(U,V):
    return span(U+V)

@lru_cache(None)
def meet(U,V):
    return tuple(x for x in U if x in V)

def dim(U):
    return len(U).bit_length()

def sumspaces(L):
    out = ()
    for K in L:
        out = add(out,K)
    return out

def interspaces(L):
    it = iter(L)
    ans = next(it)
    for K in it:
        ans = meet(ans,K)
    return ans

def allspaces(n):
    return tuple(sorted({span(c) for i in range(n+1)
                for c in combinations(range(1,1<<n),i)}, key=lambda K:(len(K),K)))

def depth_cut(K, full):
    n = dim(full)
    Z = ()
    for _ in range(n):
        Z = sumspaces(meet(add(Z,A),add(Z,B)) for A,B in combinations(K,2))
    P = [add(Z,A) for A in K]
    Y = full
    for _ in range(n):
        Y = interspaces(add(meet(Y,A),meet(Y,B)) for A,B in combinations(P,2))
    return Y

def raw_objective(K, spaces):
    return {U:sum(dim(U)-dim(meet(U,A)) for A in K) for U in spaces}

def best(scores, c):
    def val(U):
        return scores[U]*c.denominator - c.numerator*dim(U)
    m = min(map(val,scores))
    return sumspaces(U for U in scores if val(U)==m)

def all_cuts(K, spaces):
    n,k=dim(spaces[-1]),len(K)
    scores=raw_objective(K,spaces)
    grid=sorted({Fraction(j,d) for d in range(1,n+1) for j in range(k*d+1)})
    answers={c:best(scores,c) for c in grid}
    mu=[]
    for c,U in answers.items():
        assert len(mu)<=dim(U)
        mu.extend([c]*(dim(U)-len(mu)))
    assert sum(mu) == scores[spaces[-1]]
    return answers,mu

def entries(flag):
    a=[]
    for j,U in flag:
        a.extend([j]*(dim(U)-len(a)))
    return a

def work():
    rng=Random(16)
    n=3
    spaces=allspaces(n)
    full=spaces[-1]
    bases=[B for B in combinations(full,n) if span(B)==full]
    assert len(spaces)==16 and len(bases)==28
    masks={K:sum(1<<i for i,B in enumerate(bases)
               if span(tuple(v for v in B if v in K))==K) for K in spaces}
    def good(K):
        out=(1<<len(bases))-1
        for A in K:
            out &= masks[A]
        return out
    coordinates=[[span(C) for j in range(n+1) for C in combinations(B,j)] for B in bases]
    prices=[(1,1),(1,3),(3,1)]
    def distance(U,V,a,b):
        s=dim(meet(U,V))
        return a*(dim(U)-s)+b*(dim(V)-s)
    minima={(A,a,b):[min(distance(A,V,a,b) for V in C) for C in coordinates]
            for A in spaces for a,b in prices}
    count=Counter()
    for k in (3,4):
        r,C=rounds(n,k,False)
        for K in combinations_with_replacement(spaces,k):
            ans,mu=all_cuts(K,spaces)
            # Compute slopes in sixths, to check the bounds without rounding.
            sums=[int(6*sum(mu[:i])) for i in range(n+1)]
            assert sums[-1]==6*sum(n-dim(U) for U in K)
            f=[(0,full)]
            order=list(K)
            for h in range(1,r+1):
                if h%2:
                    rng.shuffle(order)
                else:
                    order.reverse()
                for V in order:
                    f=one_step(f,V,add,meet)
                a=entries(f)
                for j,S in enumerate(sums):
                    D=h*S-6*sum(a[:j])
                    assert 0<=D<=3*k*j*(n-j)
                assert all(abs(6*a[j]-h*(sums[j+1]-sums[j])) <= 3*k*(n-1) for j in range(n))
                if h==1:
                    E=sum(x*x for x in a)-sum(n-dim(add(A,B)) for A in K for B in K)
                    assert (E==0)==bool(good(K))
            for c,U in ans.items():
                x=next((V for j,V in reversed(f) if j<=int(r*c+C)),())
                assert x==U
            if k==4:
                assert ans[Fraction(2)]==depth_cut(K,full)
            G=sum(x*x for x in mu)-sum(n-dim(add(A,B)) for A in K for B in K)
            assert G>=0 and (G==0)==bool(good(K))
            deletion=all(good(K[:i]+K[i+1:]) for i in range(k))
            frac=[x-int(x) for x in mu]
            if deletion:
                assert G==Fraction(k*E,2*(k-1))
                assert E==Fraction(2*(k-1),k-2)*sum(x*(1-x) for x in frac)
                count['minimal failures'] += bool(G)
            for a,b in prices:
                costs=[minima[A,a,b] for A in K]
                actual=min(map(sum,zip(*costs)))
                predicted=sum(min(a*(1-x),b*x) for x in frac)
                assert predicted<=actual
                if deletion:
                    assert actual==predicted
                count['prices']+=1
            count['flags']+=1
            count['cuts']+=len(ans)
            count['passes']+=r
    print('F2^3, multisets of three or four subspaces, all unordered ambient bases')
    print('  configurations',count['flags'],'passes',count['passes'],'rational cuts',count['cuts'])
    print('  price comparisons',count['prices'],'minimal failures',count['minimal failures'])
    # All pairs of binary two by two matrices. Exhaustive search on the domain,
    # compared to the graph recipe with no optimization oracle.
    def matrix(M):
        return [[(M>>(2*i+j))&1 for j in range(2)] for i in range(2)]
    def apply(M,x):
        return sum((((M>>(2*i)) & x).bit_count()&1)<<i for i in range(2))
    result=Counter()
    for A,B in product(range(16),repeat=2):
        db=allspaces(2)
        def image(U):
            return span(tuple(apply(M,x) for x in U for M in (A,B)))
        score=lambda U:dim(U)-dim(image(U))
        opt=max(map(score,db))
        target=sumspaces(U for U in db if score(U)==opt)
        U,V,r=shrunk([matrix(A),matrix(B)],2)
        unpack=lambda rows:span(tuple(x+2*y for x,y in rows))
        assert unpack(U)==target and unpack(V)==image(target) and r==2-opt
        result[r]+=1
    print('F2^2, ordered matrix pairs by noncommutative rank',sorted(result.items()))
    for p in (0,3,5):
        S=Spaces(2,p)
        lines=[S.basis([v]) for v in ((1,0),(0,1),(1,1))]
        assert S.optimizer(lines,Fraction(149,100))==()
        assert S.optimizer(lines,Fraction(3,2))==S.top
        U,V,r=shrunk([[[1,0],[0,0]],[[0,1],[0,0]]],p)
        assert (len(U),len(V),r)==(2,1,1)
    print('Q, F3 and F5, exact cuts on either side of 3/2 and an extremal shrunk space')

if __name__=='__main__':
    work()
