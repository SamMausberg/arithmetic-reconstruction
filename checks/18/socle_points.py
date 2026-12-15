"""Compute the graded socle from finite point evaluations. No multiplication tables as input."""
from ranks import K, reps, inv, mod3, mul, sub

M={a:{b:mod3(mul[a][b]) for b in K} for a in K}
S={a:{b:mod3(sub[a][b]) for b in K} for a in K}
def times(x,y):
    return [M[a][b] for a,b in zip(x,y)]

def reduce_row(v,basis):
    for j,w in basis.items():
        if v[j]:
            row=M[v[j]]
            v=[S[a][row[b]] for a,b in zip(v,w)]
    return v

def insert(v,basis):
    v=reduce_row(v,basis)
    for i,a in enumerate(v):
        if a:
            row=M[mod3(inv[a])]
            basis[i]=[row[b] for b in v]
            return

def graded(points):
    coords=list(zip(*points))
    n=len(points)
    assert n==252
    V={i:{} for i in range(-4,0)}
    V[0]={0:[1]*n}
    for d in range(1,12):
        B=V[d-4].copy()
        for x in coords:
            if len(B)==n:
                break
            for v in V[d-1].values():
                insert(times(v,x),B)
                if len(B)==n:
                    break
        V[d]=B
    return V,coords

V,coords=graded(reps())
print("degree dim rank socle")
for d in range(11):
    current=[row for j,row in V[d].items() if j not in V[d-4]]
    images={}
    for v in current:
        w=[]
        for x in coords:
            w.extend(reduce_row(times(v,x),V[d-3]))
        insert(w,images)
    print(d,len(current),len(images),len(current)-len(images),flush=True)

