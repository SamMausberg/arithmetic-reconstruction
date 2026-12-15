"""Exact nonlinear checks on the entropy identity, without floating point.

On m equally likely points, let h(Z)=product n^n over nonempty cell sizes.
Then m*H(Z)=m log2(m)-log2 h(Z). Exponentiating m times the inequality
therefore gives a comparison of integers.
"""
from checks import basis,space,dot,rank16
from itertools import product,combinations_with_replacement
from collections import Counter
from math import prod
from random import Random

def canonical(z):
    names={}
    return tuple(names.setdefault(x,len(names)) for x in z)
def size(*signals):
    return prod(n**n for n in Counter(zip(*signals)).values())
def observe(plane,m):
    B=basis(plane)
    return canonical(tuple(dot(i%4,x) for x in B) for i in range(m))
def score(A,D,Z,F,W):
    # Returns numerator and denominator for
    # 2^{m[H(Z|W)+H(D|Z)+I(F;Z|A)]}.
    return (size(W)*size(Z)*size(A)*size(A,F,Z),
            size(Z,W)*size(D,Z)*size(A,F)*size(A,Z))
V=range(4)
spaces=sorted({space(t) for t in product(V,repeat=2)},key=lambda X:(len(X),sorted(X)))
pairs=[(x,y) for x in spaces for y in spaces if x<=y]
def rank(triple):
    L,U=zip(*triple)
    # A twisted minor has degree at most two.
    M=[[(2 if (i,j)==(1,0) else 1)*dot(x,y) for j,l in enumerate(L) for x in basis(l)]
        for i,u in enumerate(U) for y in basis(a for a in V if not any(dot(a,b) for b in u))]
    return rank16(M)
def test():
    parts=sorted({canonical(z) for z in product(range(4),repeat=4)})
    assert len(parts)==15
    obs={s:observe(s,4) for s in spaces}
    tables={(i,j):[[score(obs[pairs[i][1]],obs[pairs[i][0]],u,obs[pairs[j][1]],v)
                      for v in parts] for u in parts] for i,j in product(range(len(pairs)),repeat=2)}
    total=0
    for i,j,k in combinations_with_replacement(range(len(pairs)),3):
        bound=1<<(4*rank([pairs[i],pairs[j],pairs[k]]))
        A=tables[i,j]
        B=tables[j,k]
        C=tables[k,i]
        equal=False
        for u,v,w in product(range(15),repeat=3):
            a,x=A[u][v]
            b,y=B[v][w]
            c,z=C[w][u]
            assert a*b*c>=x*y*z*bound
            equal |= a*b*c==x*y*z*bound
            total+=1
        assert equal
    print(total,"deterministic cases on F2^2, with exact attainment for every interval triple.")
    # Each of four points now has four equally likely copies. Random functions
    # of the copy index and input allow correlated auxiliaries.
    rng=Random(456701)
    obs={s:observe(s,16) for s in spaces}
    for _ in range(4000):
        T=rng.choices(pairs,k=3)
        A=[obs[u] for l,u in T]
        D=[obs[l] for l,u in T]
        Z=[rng.choices(range(rng.randint(1,8)),k=16) for j in range(3)]
        r=rank(T)
        for step in (-1,1):
            a,b=zip(*(score(A[i],D[i],Z[i],A[(i+step)%3],Z[(i+step)%3]) for i in range(3)))
            assert prod(a)>=prod(b)*(1<<(16*r))
    print("4000 seeded examples with shared randomness, both cyclic orders, exact integer arithmetic.")
if __name__=='__main__':test()
