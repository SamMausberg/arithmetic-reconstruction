"""Independent characteristic-three calculation in the normalization.
A pair models a Gaussian integer modulo 3^4. Each list of length 9 stores
one coefficient per inertia orbit. The four weights are 1,theta,theta^2,
theta^3 where theta^4=3 after normalization of the formal parameter.
"""
from itertools import product
from functools import lru_cache
m=81
zero,one,i=(0,0),(1,0),(0,1)
def scalar(n): return (n%m,0)
def add(a,b): return ((a[0]+b[0])%m,(a[1]+b[1])%m)
def sub(a,b): return ((a[0]-b[0])%m,(a[1]-b[1])%m)
def mul(a,b): return ((a[0]*b[0]-a[1]*b[1])%m,(a[0]*b[1]+a[1]*b[0])%m)
def power(a,n):
    b=one
    while n:
        if n%2: b=mul(a,b)
        a=mul(a,a)
        n//=2
    return b
def red(a): return (a[0]%3,a[1]%3)
def inv(a):
    n=pow(a[0]**2+a[1]**2,-1,m)
    return (n*a[0]%m,-n*a[1]%m)
def dot(a,b):
    s=zero
    for x,y in zip(a,b): s=add(s,mul(x,y))
    return s
def inverse(rows):
    n=len(rows)
    rows=[r[:]+[scalar(int(l==j)) for j in range(n)] for l,r in enumerate(rows)]
    for col in range(n):
        pivot=next(j for j in range(col,n) if red(rows[j][col])!=zero)
        rows[pivot],rows[col]=rows[col],rows[pivot]
        t=inv(rows[col][col])
        rows[col]=[mul(x,t) for x in rows[col]]
        for j in range(n):
            if j==col: continue
            t=rows[j][col]
            rows[j]=[sub(a,mul(t,b)) for a,b in zip(rows[j],rows[col])]
    return [r[n:] for r in rows]
field=list(product(range(3),repeat=2))
def teich(a):
    b=power(a,9**3)
    assert red(b)==a and power(b,9)==b
    return b
def plane(a,b):
    return tuple(sorted((red(add(mul(x,a[0]),mul(y,b[0]))),
                         red(add(mul(x,a[1]),mul(y,b[1]))))
                         for x,y in product(map(scalar,range(3)),map(scalar,range(3)))))
vec=list(product(field,repeat=2))
planes=set()
for a,b in product(vec,repeat=2):
    if red(sub(mul(a[0],b[1]),mul(a[1],b[0])))==zero: continue
    if sum(x[0]*y[1]-x[1]*y[0] for x,y in zip(a,b))%3==0: planes.add(plane(a,b))
assert len(planes)==36
orbits=[]
while planes:
    L=min(planes)
    orbit={tuple(sorted((red(mul(t,a)),red(mul(t,b))) for a,b in L)) for t in field if t!=zero}
    assert len(orbit)==4 and orbit<=planes
    orbits.append(L)
    planes-=orbit
assert len(orbits)==9
pairs=list(product(range(3),repeat=2))
data=[]
for L in orbits:
    pts=[(teich(a),teich(b)) for a,b in L]
    E=[[mul(power(x,r),power(y,s)) for r,s in pairs] for x,y in pts]
    F=inverse(E)
    C=[]
    for j in (0,1):
        output=[power(v[j],3) for v in pts]
        v=[dot(row,output) for row in F]
        assert [dot(row,v) for row in E]==output
        assert all(t==zero for t,rs in zip(v,pairs) if sum(rs) not in [1,3])
        C.append(dict(zip(pairs,v)))
    data.append(C)
X=[]
for a,b in data:
    X.append((mul(add(a[1,0],b[0,1]),inv(scalar(2))),
              mul(sub(a[1,0],b[0,1]),inv((0,2))),mul(a[0,1],inv(i))))
@lru_cache(None)
def ev(t):
    return [mul(mul(power(x,t[0]),power(y,t[1])),power(z,t[2])) for x,y,z in X]
def mon(d):
    for x in range(d+1):
        for y in range(d-x+1): yield (x,y,d-x-y)
bases=[]
for w in range(4):
    piv={}
    B=[]
    for t in list(mon(w))+list(mon(w+4)):
        row=ev(t)[:]
        for j,v in enumerate(row):
            if red(v)==zero: continue
            if j in piv:
                row[:]=[sub(a,mul(v,b)) for a,b in zip(row,piv[j])]
            else:
                piv[j]=[mul(a,inv(v)) for a in row]
                B.append(t)
                break
    assert len(B)==9
    bases.append((B,inverse([list(r) for r in zip(*map(ev,B))])))
def express(w,v):
    # Columns in each basis are theta^w times the rescaled evaluations,
    # with a further factor of 3 exactly in degrees w+4.
    B,F=bases[w]
    out=[]
    for t,r in zip(B,F):
        z=dot(r,v)
        if sum(t)>=4:
            assert red(z)==zero
            z=tuple(a//3 for a in z)
        out.append(red(z))
    return out
def coords(t):
    d=sum(t)
    return express(d%4,[mul(a,scalar(3**(d//4))) for a in ev(t)])
for j in range(2):
    for a,b in pairs:
        if a+b in (1,3): express((3-a-b)//2,[D[j][a,b] for D in data])
for B,_ in bases:
    for t in B:
        for j in range(3):
            coords(tuple(x+int(j==l) for l,x in enumerate(t)))
Z=[zero]*9
assert coords((1,1,1))==Z
for a,b in [(0,1),(0,2),(1,2)]:
    f=lambda j,k:tuple(3*int(r==j)+int(r==k) for r in range(3))
    assert coords(f(a,b))==coords(f(b,a))
assert all(red(add(x,add(y,z)))==zero for x,y,z in
           zip(coords((4,0,0)),coords((0,4,0)),coords((0,0,4))))
assert all(coords(t)==Z for t in mon(7))
assert any(coords(t)!=Z for t in mon(6))
print("9 orbits of 4 planes. Gaussian coefficients modulo",m)
print("Basis degrees in the four inertia weights")
for B,_ in bases: print(*map(sum,B))
print("All coefficients included. All 108 generator products integral.")
print("Five defining relations vanish mod 3. The seventh power is zero, the sixth is nonzero.")
