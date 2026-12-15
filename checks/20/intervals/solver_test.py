"""Compare the prime-field solver with direct search, including its factor maps."""
from itertools import combinations_with_replacement, product
from collections import Counter
from checks import basis, space, add2, d2
from triple import solve
import json

def check():
    V=frozenset(range(8))
    subspaces=sorted({space(t) for t in product(V,repeat=3)},key=lambda x:(len(x),sorted(x)))
    pairs=[(l,u) for l in subspaces for u in subspaces if l<=u]
    middle={p:[s for s in subspaces if p[0]<=s<=p[1]] for p in pairs}
    bases={A:[[x&1,(x>>1)&1,(x>>2)&1] for x in basis(A)] for A in subspaces}
    counts=Counter()
    for B in combinations_with_replacement(pairs,3):
        L,U=zip(*B)
        if add2(L[0],add2(*L[1:]))!=V or len(U[0]&U[1]&U[2])>1: continue
        best=min(d2(*Y) for Y in product(*(middle[p] for p in B)))
        out=solve(3,2,[bases[x] for x in L],[bases[x] for x in U])
        assert best==out['minimum_defect']
        zero=L[0]&add2(*L[1:])<=add2(U[0]&U[1],U[0]&U[2])
        assert out["cost"]==(3+best if zero else "infinite")
        counts[out["cost"]]+=1
    assert sum(counts.values())==7962
    print("All reduced binary triples in dimension 3, by cost:",dict(counts))
    with open('example.json') as f: data=json.load(f)
    for p in [2,3,5,7,11,101]:
        data["p"]=p
        out=solve(**data)
        assert out["cost"]==6 and out["minimum_defect"]==1
        for copies in (2,3):
            inp={key:[[([0]*(5*t)+v+[0]*(5*(copies-1-t))) for t in range(copies) for v in B] for B in data[key]] for key in ("L","U")}
            out=solve(5*copies,p,**inp)
            assert out["cost"]==6*copies and out["minimum_defect"]==copies
    print("Optimal encoder and decoder checked on 1, 2 and 3 copies of the 5-dimensional example over F2,F3,F5,F7,F11,F101.")

if __name__=="__main__": check()
