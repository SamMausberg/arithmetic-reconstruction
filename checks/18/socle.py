"""Use the corrected multiplication table to compute all homogeneous socle ranks."""
from collections import Counter
from pathlib import Path
import hashlib

data = Path("multiplication.txt").read_bytes()
assert hashlib.sha256(data).hexdigest()==Path(__file__).with_name("corrected.sha256").read_text().split()[0]
rows = iter(data.splitlines())
degree = []
for i in range(1008):
    j,*exps = map(int,next(rows).split())
    assert i==j and len(exps)==6
    degree.append(sum(exps))
vectors = [{} for i in degree]
for line in rows:
    i,k,j,x,y = map(int,line.split())
    assert 0<=k<6 and degree[j]==degree[i]+1 and y==0 and 0<x<3
    key=1008*k+j
    assert key not in vectors[i]
    vectors[i][key]=x

def rank(rows):
    pivots={}
    for v in rows:
        v=v.copy()
        while v:
            i=min(v)
            f=v[i]
            if i not in pivots:
                pivots[i]={j:t*f%3 for j,t in v.items()}
                break
            for j,t in pivots[i].items():
                z=(v.get(j,0)-t*f)%3
                if z:
                    v[j]=z
                else:
                    v.pop(j,None)
    return len(pivots)

print("degree dim rank socle")
for d,n in sorted(Counter(degree).items()):
    vs=[v for i,v in enumerate(vectors) if degree[i]==d]
    r=rank(vs)
    transpose={}
    for i,v in enumerate(vs):
        for j,t in v.items():
            transpose.setdefault(j,{})[i]=t
    assert r==rank(transpose.values())
    print(d,n,r,n-r)

