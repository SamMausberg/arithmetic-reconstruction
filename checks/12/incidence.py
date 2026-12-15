"""Schrodinger representation on F_3^3. All arithmetic is exact.
Basis functions are pi^ceil(|a|/2) x^a on {-1,0,1}^3, pi=zeta-1.
Interpolation divides by 2 in each coordinate, so the denominator 8
is a local unit. The Fourier factor zeta/pi differs from 1/(1+2*zeta) by a unit.
"""
from itertools import product
from collections import Counter, deque

A = list(product(range(3), repeat=3))
X = list(product((0,1,-1),repeat=3))
n = len(A)
deg = [(sum(a)+1)//2 for a in A]

def mon(a,x):
    return x[0]**a[0]*x[1]**a[1]*x[2]**a[2]

def interp(a,x):
    s = 1
    for b,y in zip(a,x):
        s *= (2*int(y==0),y,1-3*int(y==0))[b]
    return s

def reduce_entry(c,e):
    u,v = c[0]-c[2],c[1]-c[2]
    for _ in range(-e):
        assert (u+v)%3 == 0
        h = (u+v)//3
        u,v = -u+h,-h
    return 0 if e>0 else (2*(u+v))%3

def reduce_matrix(f,den=0):
    t = [list(f(x)) for x in X]
    rows = []
    for i,a in enumerate(A):
        vals = [(interp(a,x),row) for x,row in zip(X,t) if interp(a,x)]
        r = []
        for j,b in enumerate(A):
            c = [0,0,0]
            for m,row in vals:
                for y,k in row:
                    c[k%3] += m*mon(b,y)
            r.append(reduce_entry(c,deg[j]-deg[i]-den))
        rows.append(r)
    return rows

def inverse(g):
    u = [x[:] + e for x,e in zip(g,Id)]
    for i in range(n):
        j = next(j for j in range(i,n) if u[j][i])
        u[j],u[i] = u[i],u[j]
        u[i] = [x*u[i][i]%3 for x in u[i]]
        for j in range(n):
            if j!=i and u[j][i]:
                c = u[j][i]
                u[j] = [(x-c*y)%3 for x,y in zip(u[j],u[i])]
    return [row[n:] for row in u]

def mult(g,h):
    result = []
    for row in g:
        v = [0]*n
        for t,w in zip(row,h):
            if t:
                v = [x+t*y for x,y in zip(v,w)]
        result.append([x%3 for x in v])
    return result

Id = [[int(i==j) for j in range(n)] for i in range(n)]
gens = []
def add(f,act,den=0):
    g = reduce_matrix(f,den)
    h = inverse(g)
    assert mult(g,h)==Id
    gens.append((act,g,h))

moves=[]
for i in range(3):
    def fourier(v,i=i):
        v = list(v)
        v[i],v[3+i] = -v[3+i]%3,v[i]
        return tuple(v)
    add(lambda x: [(x[:i]+(t,)+x[i+1:],1+x[i]*t) for t in (0,1,-1)], fourier,1)
    for j in range(i,3):
        def shear(v,i=i,j=j):
            v = list(v)
            v[i+3]=(v[i+3]+v[j])%3
            v[j+3]=(v[j+3]+v[i])%3
            return tuple(v)
        add(lambda x: [(x,x[i]*x[j])],shear)
    z=reduce_matrix(lambda x: [(x,x[i])])
    inverse(z)
    moves.append(z)
    for j in range(3):
        if i!=j:
            inverse(reduce_matrix(lambda x: [(x[:i]+((x[i]+x[j]+1)%3-1,)+x[i+1:],0)]))
    inverse(reduce_matrix(lambda x: [(x[:i]+((x[i]+1)%3-1,)+x[i+1:],0)]))

# Products reduce by x^3=x. The only coefficient other than 1 is
# a positive power of pi, hence zero in the residue algebra.
ops = []
for i,a in enumerate(A):
    op = []
    for j,b in enumerate(A):
        k=A.index(tuple(0 if u+v==0 else 1+(u+v-1)%2 for u,v in zip(a,b)))
        e=deg[i]+deg[j]-deg[k]
        assert e>=0
        if e==0:
            op.append((j,k))
    ops.append(op)
    if i:
        assert all(deg[k]>deg[j] for j,k in op)

def packed(rows):
    a=b=0
    for row in rows:
        for x in row:
            a=(a<<1)+(x==1)
            b=(b<<1)+(x==2)
    return a,b

def rank(cols):
    basis={}
    for a,b in cols:
        while a|b:
            k=(a|b).bit_length()-1
            if b>>k:
                a,b=b,a
            if k not in basis:
                basis[k]=(a,b)
                break
            c,d=basis[k]
            x,y=~(a|b),~(c|d)
            a,b=(a&y)|(x&d)|(b&c),(b&y)|(x&c)|(a&d)
    return len(basis)

# All affine indicators with their prescribed powers are obtained
# from 1 by partial Fourier transforms, linear changes and translations.
# Conversely, check that the orbit of 1 already spans modulo pi.
moves += [g for _,g,_ in gens]
vectors=[Id[0]]
for v in vectors:
    for g in moves:
        w=[sum(x*y for x,y in zip(r,v))%3 for r in g]
        if rank([packed([x]) for x in vectors+[w]])>len(vectors):
            vectors.append(w)
assert len(vectors)==n
print("Rank generated from 1",len(vectors))

# Dimension of D_0 intersect C D_0 C^{-1} by solving X C = C Y.
def intersection(c):
    cols=[]
    for op in ops:
        left=[[0]*n for _ in A]
        right=[[0]*n for _ in A]
        for j,k in op:
            for t in range(n):
                left[k][t]=(left[k][t]+c[j][t])%3
                right[t][j]=c[t][k]
        cols.extend((packed(left),packed(right)))
    return 2*n-rank(cols)

base=frozenset((0,0,0)+v for v in A)
seen={base}
queue=deque([(base,Id,Id)])
profiles=Counter()
labels=set()
projections=set()
while queue:
    L,c,h=queue.popleft()
    assert mult(h,c)==Id
    r=intersection(c)
    assert r==len(base & L)
    profiles[r]+=1
    projections.add(frozenset(v[:3] for v in L))
    # x is a unit in the coordinate algebra iff its constant coefficient
    # is nonzero. Transport this test by C^{-1}.
    row=h[0]
    f=next(x for x in row if x)
    labels.add(bytes(f*x%3 for x in row))
    for act,g,inv in gens:
        M=frozenset(map(act,L))
        if M not in seen:
            seen.add(M)
            queue.append((M,mult(g,c),mult(h,inv)))
assert len(projections)==28
assert len(labels)==len(seen)==1120
print("Lagrangians",len(seen),"projections",len(projections),"distinct unit tests",len(labels))
print("Intersection dimension with the coordinate algebra and count",sorted(profiles.items()))
