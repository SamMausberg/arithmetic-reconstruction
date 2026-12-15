"""Read the maximal valid sum/product depths produced by rings.cpp."""
import sys
from random import Random

def make_order(depths,D,seed):
    tests={frozenset(i for i,t in enumerate(depths) if t[law]>=n)
           for law in (0,1) for n in range(2,D+1)}
    nodes={frozenset(range(len(depths)))}
    for test in tests:
        nodes |= {v & test for v in nodes}
    pack=sorted(nodes,key=lambda x:tuple(sorted(x)))
    Random(seed).shuffle(pack)
    return [frozenset(i for i,B in enumerate(pack) if A < B) for A in pack]

def recover(below):
    covers=[r.difference(*(below[i] for i in r)) for r in below]
    J={i for i,r in enumerate(covers) if len(r)==1}
    atoms={i for i in J if not (below[i]&J)}
    assert len(atoms)==2
    one={i for i in J if len((below[i]|{i})&atoms)==1}
    counts={len(below[i]&one) for i in J if atoms <= below[i]}
    m=2
    while m in counts:
        m+=1
    return m,sorted(counts)

for line in sys.stdin:
    q,D,*xs=line.split()
    q,D=int(q),int(D)
    ds=[tuple(map(int,t.split(','))) for t in xs]
    for seed in range(12):
        below=make_order(ds,D,seed)
        result,counts=recover(below)
        assert result==min(q,D),(q,D,result,counts)
    print(f'q={q}, D={D}, normalized profiles={q**(q*D-2):,}, nodes={len(below)}, observed={counts}, returned={result}')
