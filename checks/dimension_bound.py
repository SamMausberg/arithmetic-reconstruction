"""Dimension-bounded three-law orders. Uses only the coefficient list from Q."""
from pathlib import Path
from random import Random
import sys
sys.dont_write_bytecode = True
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here/'03'))
from implications import demands, characteristic

def encoded(q,d):
    F=d//2
    tests={demands(q,(law,g,r)) for law in 'MS' for g in range(1,F+1) for r in range(1,F//g+1)}
    tests|={demands(q,('C',1,h)) for h in range(1,d+1)}
    J=[r for r in tests if r!=frozenset().union(*(s for s in tests if s<r))]
    Random(q*12345+d).shuffle(J)
    return [{i for i,x in enumerate(J) if x<y} for y in J]

def decode(order,d):
    F=d//2
    if F==1:
        return (2,d-len(order))
    atoms={i for i,r in enumerate(order) if not r}
    if len(atoms)==2:
        return (2,d-2)
    assert len(atoms)==3
    common=[len(r) for r in order if atoms<=r]
    if common:
        p=min(common)//2+1
    else:
        k=sum(len(r&atoms)>=2 for r in order)
        p=F+1-(sum(F//j for j in range(2,F+1))-k)
    Z=sum(F//j for j in range(1,F+1,p))
    B=sum(F//j for j in range(1,F+1) if j%p)
    return (p,d-2-(len(order)-Z-B))

if __name__=='__main__':
    count=0
    for q in (2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,49,64,81,121):
        p=characteristic(q)
        for d in range(2,45):
            assert decode(encoded(q,d),d)==(min(p,d//2+1),(d-2)//(q-1)),(q,d)
            count+=1
    print('Shuffled dimension-bounded orders checked:',count)
    print('Fields of size 7 and 11 agree for D in', [d for d in range(2,45) if decode(encoded(7,d),d)==decode(encoded(11,d),d)])
