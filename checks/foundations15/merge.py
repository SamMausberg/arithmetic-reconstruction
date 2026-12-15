"""Independent finite checks for the filtration and witness formulas.

All subobjects below are literal subsets of an elementary abelian 2-group.
No part of these bounded checks is used to prove the general assertions.
"""
from functools import reduce
from itertools import combinations, product
from math import comb
from quotients import join, dim, spaces, cube

O = frozenset((0,))

def sums(xs):
    return reduce(join, xs, O)

def meet(V, xs):
    return reduce(frozenset.intersection, xs, V)

def pair(X,Y):
    return sum(dim(X[-1])-dim(join(x,y)) for x in X for y in Y)

def fold(V, flags):
    A = [V]
    for X in flags:
        A = [sums(x & y for a,x in enumerate(A) for b,y in enumerate(X) if a+b==d)
             for d in range(len(A)+len(X)-1)]
    return A

def gap(V, flags):
    B = fold(V, flags)
    return pair(B,B)-sum(pair(X,Y) for X in flags for Y in flags)

def losses(V, flags):
    """Take preimages in V when computing a sum or intersection modulo Z."""
    result=[]
    for i in range(1,len(flags)):
        A=fold(V,flags[:i])
        subtotal=[0]*len(A)
        for Z in flags[i][:-1]:
            P=fold(V,[[join(Z,L) for L in F] for F in flags[:i]])
            for d,(B,C) in enumerate(zip(A,P,strict=True)):
                assert join(Z,B)<=C
                subtotal[d]+=dim(C)-dim(join(Z,B))
        result.append(subtotal)
    assert 2*sum(map(sum,result))==gap(V,flags)
    return result

def flags():
    V, hs = spaces(3)
    # Enumerate unordered bases and record which flags they split.
    bases = [B for B in combinations(V-O,3) if len(sums(frozenset((0,x)) for x in B))==8]
    choices = [(x,y,V) for x in hs for y in hs if O < x < y < V]
    split = {X:{B for B in bases if all(sum(x in h for x in B)==dim(h) for h in X)}
             for X in choices}
    good = 0
    for F in product(choices, repeat=3):
        D = gap(V,F)
        losses(V,F)
        co = bool(set.intersection(*(split[X] for X in F)))
        assert D>=0 and (D==0)==co
        good += co
    print(f"F2^3: {len(choices)**3} ordered triples of full flags. {good} split in a common basis.")

def witness(V,H):
    k=len(H)
    # Omit j and compare the two ways to impose the other congruences.
    def lam(S,j):
        B = sums(H[i] for i in S)
        P = join(B,H[j])
        rest = [H[i] for i in range(k) if i not in S and i!=j]
        return dim(meet(V, (join(P,X) for X in rest)))-dim(join(P,meet(V,rest)))
    terms = []
    for d in range(1,k-1):
        values = {lam(S,j) for S in combinations(range(k),d-1) for j in range(k) if j not in S}
        assert len(values)==1
        v=values.pop()
        lo = sums(meet(V,T) for T in combinations(H,k-d))
        hi = meet(V,(sums(T) for T in combinations(H,d+1)))
        assert dim(hi)-dim(lo)==comb(k-1,d)*v
        terms.append(v)
    expected=2*sum(comb(k-3,i)*v for i,v in enumerate(terms))
    # Only the last choice can matter on families with distributive proper sublists.
    assert all(gap(V, [(X,V) for X in H[i:]+H[:i]])==expected for i in range(k))
    L = losses(V, [(X,V) for X in H])
    assert L[-1] == [comb(k-3,i)*v for i,v in enumerate(terms)]+[0,0]
    return terms

def families():
    V, hs = spaces(3)
    Hs = hs[1:-1]
    tests=fail=0
    for k in range(3,6):
        for H in combinations(Hs,k):
            tests+=1
            e = gap(V, [(X,V) for X in H])
            losses(V, [(X,V) for X in H])
            assert e>=0 and ((e==0)==(cube(V,H)[0]==0))
            if e and all(cube(V,list(T))[0]==0 for T in combinations(H,k-1)):
                fail+=1
                witness(V,H)
    print(f"F2^3: {tests} families of 3 to 5 proper nonzero subspaces. {fail} minimal obstructions.")

def exterior(k,t):
    a=k-1-t
    # v wedge exterior^(a-1) on the axes and the sum of the axes.
    basis = list(combinations(range(k-1),a))
    V=frozenset(range(1<<len(basis)))
    H=[]
    for I in [(i,) for i in range(k-1)]+[tuple(range(k-1))]:
        rows=[sum(1<<basis.index(tuple(sorted(T+(i,)))) for i in I if i not in T)
              for T in combinations(range(k-1),a-1)]
        H.append(sums(frozenset((0,x)) for x in rows))
    assert all(cube(V,list(T))[0]==0 for T in combinations(H,k-1))
    assert witness(V,H)==[int(t==d) for d in range(1,k-1)]
    print(f"Exterior example k={k}, t={t}: dimension {dim(V)}, gap {2*comb(k-3,t-1)}.")

if __name__=='__main__':
    flags()
    families()
    for k in range(3,7):
        for t in range(1,k-1):
            exterior(k,t)

