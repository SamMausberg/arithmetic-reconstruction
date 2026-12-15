"""Teichmuller coordinates and interpolation for dimension three at p=3."""
import sys
from itertools import product
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'16'))
from strata import planes,echelon

def representatives():
    def scale(v,a,b):
        return [((x*a-y*b)%3) for x,y in zip(v,v[3:])]+[((x*b+y*a)%3) for x,y in zip(v,v[3:])]
    forms=set()
    for L in planes(3,3):
        if len(echelon(L+[scale(v,0,1) for v in L],3))==6: forms.add(echelon(L,3))
    assert len(forms)==1008
    reps=[]
    while forms:
        L=min(forms)
        orbit={echelon([scale(v,a,b) for v in L],3) for a,b in product(range(3),repeat=2) if a or b}
        assert len(orbit)==4 and orbit<=forms
        reps.append(L)
        forms-=orbit
    return reps

mod=3**6
def sub(x,y):return ((x[0]-y[0])%mod,(x[1]-y[1])%mod)
def mul(x,y):return ((x[0]*y[0]-x[1]*y[1])%mod,(x[0]*y[1]+x[1]*y[0])%mod)
def unit(x):return x[0]%3 or x[1]%3
def inverse(x):
    z=pow(x[0]*x[0]+x[1]*x[1],-1,mod)
    return (x[0]*z%mod,-x[1]*z%mod)
def teich(x):
    a=x
    for _ in range(7):
        b=mul(a,a);b=mul(b,b);b=mul(b,b)
        a=mul(a,b)
    assert mul(a,b)==a and (a[0]%3,a[1]%3)==x
    return a
F=list(product(range(3),repeat=3))
lifts={x:teich(x) for x in product(range(3),repeat=2)}
mon=[a for a in F if sum(a)%2]
basis=[(1,0,0),(0,1,0),(0,0,1)]

def coefficients(L):
    # Odd polynomials are determined on representatives under negation.
    rows=[]
    for u in F:
        if not any(u) or next(a for a in u if a)!=1:continue
        w=[sum(x*y for x,y in zip(u,c))%3 for c in zip(*L)]
        t=[lifts[a] for a in zip(w,w[3:])]
        r=[[(1,0),a,mul(a,a)] for a in t]
        row=[mul(mul(r[0][x],r[1][y]),r[2][z]) for x,y,z in mon]
        rows.append(row+[mul(a,mul(a,a)) for a in t])
    size=len(mon)
    assert size==len(rows)==13
    for j in range(size):
        k=next(k for k in range(j,size) if unit(rows[k][j]))
        rows[j],rows[k]=rows[k],rows[j]
        b=inverse(rows[j][j]);rows[j]=[mul(v,b) for v in rows[j]]
        for k in range(size):
            if j==k:continue
            a=rows[k][j]
            if a!=(0,0): rows[k]=[sub(v,mul(a,w)) for v,w in zip(rows[k],rows[j])]
    D=[[rows[mon.index(m)][size+j] for m in basis] for j in range(3)]
    for x in range(3):
        for y in range(3):
            assert not unit(sub(D[x][y],D[y][x]))
            w=(int(x==y),0)
            for z in range(3):
                a,b=D[x][z];w=sub(w,mul((a,-b),D[z][y]))
            assert not unit(w)
    return [D[j][k] for j in range(3) for k in range(j,3)]

if __name__=="__main__":
    for L in representatives():print(*(u for c in coefficients(L) for u in c))

