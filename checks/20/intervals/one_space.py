"""Compare the minimum over W and the minimum over all intermediate triples.
Every element of the finite ambient group is represented by a small integer.
"""
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import Counter

def examine(name, n, plus):
    V=range(n)
    zero=frozenset({0})

    @lru_cache(None)
    def span(A,B):
        return frozenset(plus(a,b) for a in A for b in B)

    def cycle(a):
        xs={0}
        y=a
        while y not in xs:
            xs.add(y)
            y=plus(y,a)
        return frozenset(xs)

    spaces={zero}
    for a in V:
        spaces.update([span(S,cycle(a)) for S in spaces])
    spaces=sorted(spaces,key=lambda s:(len(s),sorted(s)))
    indices={X:i for i,X in enumerate(spaces)}
    length=[len(s).bit_length()-1 for s in spaces]
    def dim(x):return length[indices[x]]

    pairs=[(L,U) for L in spaces for U in spaces if L<=U]
    mid={P:[Y for Y in spaces if P[0]<=Y<=P[1]] for P in pairs}

    @lru_cache(None)
    def defct(A,B,C):
        return dim(A & span(B,C))-dim(span(A&B,A&C))

    values={P:[dim(P[0])-dim(P[0]&W)+dim(W)-dim(P[1]&W) for W in spaces] for P in pairs}
    @lru_cache(None)
    def delta(S,T):
        return [dim(W&T)-dim(span(S,W)) for W in spaces]

    lower={L:[dim(L)-dim(L&W) for W in spaces] for L in spaces}
    restore={P:[span(P[0],P[1]&W) for W in spaces] for P in pairs}
    counted=Counter()
    for A,B,C in combinations_with_replacement(pairs,3):
        S,T=span(A[0],span(B[0],C[0])), A[1]&B[1]&C[1]
        row=zip(values[A],values[B],values[C],delta(S,T))
        target=min(defct(*Y) for Y in product(mid[A],mid[B],mid[C]))
        dmin=n
        slices=set()
        for i,z in enumerate(row):
            d=sum(z)
            assert defct(restore[A][i],restore[B][i],restore[C][i])<=d
            dmin=min(dmin,d)
            if d==target:
                W=spaces[i]
                k=sum(lower[z][i] for z in (A[0],B[0],C[0]))-dim(span(S,W))+dim(W)
                slices.add(k)
        assert slices==set(range(target+1))
        assert dmin==target
        counted[dmin]+=1
    print(name, "all minimum length splits verified,", len(spaces),"subgroups,", len(pairs),"intervals,", sum(counted.values()),"triples, optimal defect distribution",dict(counted))

if __name__=="__main__":
    examine("F2^3",8,lambda a,b:a^b)
    examine("Z/4 x Z/2",8,lambda a,b:((a+b)&3)|((a^b)&4))
    examine("(Z/4)^2",16,lambda a,b:((a+b)&3)|(((a&12)+(b&12))&12))
