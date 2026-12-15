"""Use actual F_p-subspaces to test simultaneous specialization of intersections."""
import runpy
from pathlib import Path
from itertools import product,combinations_with_replacement
from collections import defaultdict,Counter

source=runpy.run_path(str(Path(__file__).with_name('strata.py')))
planes=source['planes']
echelon=source['echelon']

def test(p,g):
    delta=next(a for a in range(2,p) if pow(a,(p-1)//2,p)==p-1)
    def mul(v):
        return tuple(delta*x%p for x in v[g:])+tuple(v[:g])
    points={}
    def support(rows):
        out=0
        for c in product(range(p),repeat=len(rows)):
            x=tuple(sum(v*t for v,t in zip(col,c))%p for col in zip(*rows))
            if x not in points:
                points[x]=len(points)
            out |= 1<<points[x]
        return out
    logs={p**j:j for j in range(2*g+1)}
    classes=defaultdict(list)
    for L in planes(g,p):
        a=support(L)
        w=a&support([mul(v) for v in L])
        classes[w].append(a)
    assert len(points)==p**(2*g)
    zero=1<<points[(0,)*(2*g)]
    rank={w:logs[w.bit_count()]//2 for w in classes}
    assert all(w.bit_count()==p**(2*rank[w]) for w in classes)
    both=lambda x,y:logs[(x&y).bit_count()]
    hist=Counter()
    for x,y in combinations_with_replacement(classes,2):
        u2=both(x,y)
        top=g-rank[x]-rank[y]+u2
        observed={both(v,w) for v in classes[x] for w in classes[y]}
        assert observed==set(range(u2,top+1))
        hist[u2,top]+=1
    mult=Counter()
    for v in classes[zero]:
        chosen=[]
        for w,choices in classes.items():
            matched=[z for z in choices if both(z,v)==g-rank[w]]
            assert len(matched)==int(both(v,w)==rank[w])
            if matched:chosen.append((w,matched[0]))
        assert len(chosen)<len(classes)
        for (x,l),(y,m) in combinations_with_replacement(chosen,2):
            assert both(l,m)==g-rank[x]-rank[y]+both(x,y)
        mult[len(chosen)-1]+=1
    print(f'p={p} g={g} lifts={sum(map(len,classes.values()))} points={len(classes)}')
    print('  (minimum, maximum) -> unordered pairs including equal points',sorted(hist.items()))
    print('  other points simultaneously attainable -> choices at zero',sorted(mult.items()))
for p,g in [(3,2),(5,2),(7,2),(3,3)]:
    test(p,g)
