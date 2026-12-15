"""D.3. Compare the predicted interval with actual lifts at a fixed first L."""
from pathlib import Path
from itertools import product
from collections import defaultdict,Counter
from runpy import run_path

source=run_path(str(Path(__file__).resolve().parents[1]/'16'/'strata.py'))
planes=source['planes']
echelon=source['echelon']


def check(p,g):
    delta=next(a for a in range(2,p) if pow(a,(p-1)//2,p)==p-1)
    def mul(v):return tuple(delta*x%p for x in v[g:])+tuple(v[:g])
    def vectors(rows):
        if not rows:return [(0,)*(2*g)]
        return [tuple(sum(a*x for a,x in zip(c,col))%p for col in zip(*rows))
                for c in product(range(p),repeat=len(rows))]
    def inner(x,y):return sum(x[i]*y[g+i]-x[g+i]*y[i] for i in range(g))%p
    logs={p**i:i for i in range(2*g+1)}
    classes=defaultdict(list)
    roots=[]
    if g==4:
        roots=[set(vectors([[int(j==i) for i in range(8)] for j in range(4)]))]
    for L in planes(g,p):
        if g<4:
            X=set(vectors(L))
            roots.append(X)
            W=echelon(X&{mul(x) for x in X},p)
        else:
            span=echelon(L+[mul(x) for x in L],p)
            if len(span)!=6: continue
            W=echelon([x for x in vectors(L) if all(not inner(x,y) for y in span)],p)
            X=set(vectors(L))
        classes[W].append(X)
    counts=Counter()
    for W,choices in classes.items():
        r=len(W)//2
        elements=set(vectors(W))
        for L in roots:
            t=logs[len(L&elements)]
            S=echelon([x for x in L if all(not inner(x,y) for y in W)],p)
            d=g-r-len(echelon([*W,*S,*map(mul,S)],p))//2
            predicted=set(range(t,t+g-2*r-d+1))
            actual={logs[len(L&J)] for J in choices}
            assert actual==predicted,(L,W,actual,predicted)
            counts[d]+=1
    print(f'p={p} g={g} first lifts={len(roots)} strata={len(classes)} '
          f'tests={sum(counts.values())} d histogram={sorted(counts.items())}',flush=True)


for p,g in [(3,2),(5,2),(3,3),(3,4)]:
    check(p,g)
