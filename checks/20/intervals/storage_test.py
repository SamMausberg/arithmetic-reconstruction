"""Direct comparison of Theorems 4 and 6 with finite linear computations."""
from checks import basis,space,rank16,dot
from triple import solve
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache

V=frozenset(range(8))
spaces=sorted({space(t) for t in product(V,repeat=3)}, key=lambda x:(len(x),sorted(x)))
pairs=[(l,u) for l in spaces for u in spaces if l<=u]
middle={p:[s for s in spaces if p[0]<=s<=p[1]] for p in pairs}
left={s:basis(s) for s in spaces}
right={s:basis(a for a in V if not any(dot(a,b) for b in s)) for s in spaces}
vectors={s:[[a&1,(a>>1)&1,(a>>2)&1] for a in left[s]] for s in spaces}
@lru_cache(None)
def score(A,B,C):
    return sum(len(left[x]) for x in (A,B,C))-sum(len(left[x]) for x in (A&B,A&C,B&C))
def check(B):
    L,U=zip(*B)
    best=min(score(*Y) for Y in product(*(middle[p] for p in B)))
    M=[[(2 if (s,t)==(1,0) else 1)*dot(u,l) for t,v in enumerate(L) for l in left[v]]
       for s,w in enumerate(U) for u in right[w]]
    r=rank16(M)
    result=solve(3,2,[vectors[x] for x in L],[vectors[x] for x in U],storage=True)
    assert r==best==len(result["stored_forms"])
    for times in (1,2,4):
        # Every local functional is represented by an independent 3-bit
        # vector, with agreement imposed along consecutive intersections.
        edges=[]
        signals=[]
        for i in range(3*times):
            signals.extend(x<<(3*i) for x in left[L[i%3]])
            if i:
                edges.extend((x<<(3*i))^(x<<(3*(i-1))) for x in left[U[i%3]&U[(i-1)%3]])
        entropy=len(basis(edges+signals))-len(basis(edges))
        assert times*r<=entropy<=times*r+3
    return best
if __name__=="__main__":
    counts=Counter(check(B) for B in combinations_with_replacement(pairs,3))
    print("All",sum(counts.values()),"binary triples in dimension three by number of stored bits",dict(sorted(counts.items())))
    print("The subspace minimum, pencil rank, and actual fixed-address scheme agree. Path inequalities checked for 1, 2 and 4 periods.")
