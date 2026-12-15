"""The scalar-query budget over F2. Use binary ranks, not extension-field Hom tables."""
from itertools import product
from random import Random
rng=Random(194)

def mod(a,g):
    while a.bit_length()>=g.bit_length():
        a ^= g << (a.bit_length()-g.bit_length())
    return a

def irreducibles(n):
    return [g for g in range(1<<n,2<<n)
            if all(mod(g,f) for f in range(2,2<<(n//2)))]
def pivots(X):
    d={}
    for y in X:
        while y:
            i=y.bit_length()-1
            if i not in d:
                d[i]=y
                break
            y ^= d[i]
    return d
def rank(X):return len(pivots(X))
def axes(n,g):
    E=[1<<i for i in range(n)]
    return (E,[x<<n for x in E],[x^(x<<n) for x in E],
            [x^(mod(x<<1,g)<<n) for x in E])
def tensor(x,y,width):
    u=0
    while x:
        i=x.bit_length()-1
        u ^= y<<(width*i)
        x ^= 1<<i
    return u

def dual(D,n,extra=0):
    V=[1<<i for i in range(2*n)]
    L=list(D)+[V]*extra
    A=sum(L,[])
    p=pivots(sum((1<<j for j,x in enumerate(A) if x>>i&1),0) for i in range(2*n))
    assert len(p)==2*n
    out=[];t=0
    for block in L:
        b=[]
        for _ in block:
            x=1<<t
            for j in sorted(p,reverse=True):
                if x>>j&1:x^=p[j]
            b.append(x)
            t+=1
        assert rank(b)==len(b)
        out.append(b)
    return out,t

def evalrank(A,B,w):
    return rank(tensor(x,y,w) for a,b in zip(A,B) for x in a for y in b)

pairs=0
for n in range(2,7):
    irr=irreducibles(n)
    for f,g,l in product(irr,irr,[0,2]):
        B,w=dual(axes(n,f),n,l)
        A=list(axes(n,g))+[[1<<i for i in range(2*n)]]*l
        tot=sum(len(a)*len(b) for a,b in zip(A,B))
        loss=tot-evalrank(A,B,w)
        assert loss==n*(f==g)
        # Deleting either of the last two members makes the surviving product a direct sum.
        for i in [-1,-2]:
            T=B.copy();T[i]=[]
            assert evalrank(A,T,w)==tot-len(A[i])*len(B[i])
        pairs+=1
    print('degree',n,'irreducibles',len(irr),'optimal charge',n*(len(irr)-1))
print(pairs,'direct rank and deletion checks with and without padding')
tests=0
# A generic minor has degree <= width, so any irreducible of higher degree yields generic rank.
for w in range(1,9):
    N=w+1
    g0=irreducibles(N)[0]
    for _ in range(50):
        B=[list(pivots(rng.randrange(1<<w) for j in range(rng.randint(0,w))).values()) for i in range(4)]
        d=evalrank(axes(N,g0),B,w)
        assert d%N==0
        for n in range(2,6):
            drops=0
            for g in irreducibles(n):
                v=evalrank(axes(n,g),B,w)
                assert v%n==0 and v//n<=d//N
                drops+=int(v//n<d//N)
            assert n*drops<=len(B[3])
            tests+=1
print(tests,'generic minor exception bounds on sampled probes')
