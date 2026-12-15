"""Check deletion tests over F2 by independent matrix and map enumeration."""
from functools import lru_cache
from itertools import combinations, product, permutations
from collections import defaultdict
import random

zero=frozenset([0])
def echelon(L):
    piv={}
    for x in L:
        while x:
            h=x.bit_length()
            if h not in piv:
                piv[h]=x
                break
            x^=piv[h]
    return piv
def reduce_mod(x,piv):
    for p in sorted(piv,reverse=True):
        if (x>>(p-1))&1:x^=piv[p]
    return x
@lru_cache(None)
def span(xs):
    s={0}
    for v in xs:s.update([v^w for w in s])
    return frozenset(s)
def sumspaces(xs):
    return span(frozenset().union(*list(xs)))
def survivors(A,j):
    for k in range(min(j,len(A))+1):
        for L in combinations(range(len(A)),k):
            yield sumspaces(X for i,X in enumerate(A) if i not in L)
@lru_cache(None)
def radical(A,j):
    U=sumspaces(A)
    while True:
        B=tuple(X & U for X in A)
        V=frozenset.intersection(*survivors(B,j))
        if U==V:return B
        U=V
def gltypes(A):
    return min(tuple(tuple(sorted(t[x] for x in X)) for X in A)
               for t in ((0,)+p for p in permutations((1,2,3))))
def list2(m):
    return list(product([zero]+[frozenset([0,a]) for a in (1,2,3)]+[frozenset(range(4))],repeat=m))
def dim(X):return len(X).bit_length()-1
def independent(B,t):
    return all(len(echelon(x for i in J for x in B[i]))==sum(len(B[i]) for i in J)
        for k in range(1,min(t,len(B))+1) for J in combinations(range(len(B)),k))
def test(D,s,t):
    # Quotient of the direct sum of duals by the image of the ambient dual.
    block=[tuple(echelon(X).values()) for X in D+(sumspaces(D),)*s]
    cols=sum(block,())
    Q=echelon(sum(((v>>j)&1)<<i for i,v in enumerate(cols)) for j in range(2))
    i=0;B=[]
    for L in block:
        B.append(tuple(reduce_mod(1<<h,Q) for h in range(i,i+len(L))))
        i+=len(L)
    assert independent(B,t)
    return B
def kronecker(x,y,n):
    return sum(x<<(j*n) for j in range(y.bit_length()) if (y>>j)&1)
def defect(A,B):
    C=[kronecker(x,y,2) for X,Y in zip(A,B,strict=True) for x in echelon(X).values() for y in Y]
    return len(C)-len(echelon(C))
def hom(D,A):
    # Count actual maps restricted to the source span, including rank zero.
    E=sumspaces(D)
    V=sumspaces(A)
    maps={(0,x,y,x^y) for x in V for y in V}
    vals={tuple(f[z] for z in sorted(E)) for f in maps if
         all(f[z] in X for L,X in zip(D,A) for z in L)}
    return dim(vals)
def check():
    for m in (2,3,4):
        samples=list2(m)
        iso={gltypes(A):A for A in samples}
        targets=list(iso.values())
        for t in (2,3):
            for s in range(t+1):
                admissible=[D for D in targets if radical(D,t-s)==D]
                tests=[test(D,s,t) for D in admissible]
                rows={};cls={};checks=0
                for A in samples:
                    R=radical(A,t-s)
                    K=gltypes(R)
                    # Independently check the largest fixed point against all ambient subspaces.
                    for U in (zero,*(frozenset([0,i]) for i in [1,2,3]),frozenset(range(4))):
                        C=tuple(U&X for X in A)
                        if all(V==U for V in survivors(C,t-s)):assert U<=sumspaces(R)
                    v=tuple(defect(A+(sumspaces(A),)*s,B) for B in tests)
                    if A in targets:
                        assert v==tuple(hom(D,A) for D in admissible)
                        checks+=len(v)
                    assert rows.setdefault(v,K)==K
                    assert cls.setdefault(K,v)==v
                print('m,t,s',m,t,s,'lists',len(samples),'classes',len(rows),'rank vs Hom',checks)
    # Contraction identity, including products that do not span the tensor space.
    pairs=0
    g=random.Random(1901)
    for m in (2,3,4):
        samples=list2(m)
        for A in samples:
            C=g.choice(samples)
            tensor=lambda X:tuple(span(frozenset(kronecker(x,y,2) for x in I for y in J)) for I,J in zip(X,C))
            Y=tensor(A)
            for j in range(4):
                assert radical(Y,j)==radical(tensor(radical(A,j)),j)
                pairs+=1
    print('contraction comparisons',pairs)
    A=tuple(span(frozenset([(1<<a)^(1<<b)])) for a in range(2) for b in range(2,5))
    assert frozenset.intersection(*survivors(A,2))==frozenset((0,3))
    assert radical(A,2)==(zero,)*6
    print('K2,3: dimensions 4, 1, 0')
if __name__=='__main__':check()
