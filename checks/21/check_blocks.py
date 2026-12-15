"""Exact tests over F4 for the six cubes and for the maps used to lift them."""
from itertools import product
from random import Random
from check_cubes import m, dot, plus as add, times as mul, one, transpose, bar, symmetric

def zero(n,k=None):
    return ((0,)*(n if k is None else k),)*n

def diag(v):
    return tuple(tuple(a if i==j else 0 for j in range(len(v))) for i,a in enumerate(v))

def power3(A):
    return mul(mul(A,A),A)

def total(arrays):
    it=iter(arrays)
    A=next(it)
    for X in it: A=add(A,X)
    return A

def cubes(*L):
    return total(map(power3,L))

def star(A,block):
    if block==1: return transpose(A)
    n=len(A)
    return tuple(tuple(A[j^1][i^1] for j in range(n)) for i in range(n))

def construct(T,block):
    """block is one for the standard symmetric form, two for the alternating form."""
    assert T==star(T,block)
    n=len(T)
    k=(n//(2*block))*block
    assert k>0 and n in (2*k,2*k+block)
    # Build X and D using the last diagonal group, if present.
    labels=[(1,0)]*k+[(0,1)]*k+[(1,1)]*(n-2*k)
    a=[[0]*n for _ in range(n)]
    s=[[0]*n for _ in range(n)]
    for i in range(k):
        s[i][k+i]=s[k+i][i]=1
    for i in range(n-2*k):
        a[i][2*k+i]=a[2*k+i][i]=1
        for j in range(n-2*k):
            s[i][j]=T[2*k+i][2*k+j]
    for i,j in product(range(k),repeat=2):
        a[i][j]=s[i][j]^T[k+i][k+j]
    s=tuple(map(tuple,s))
    err=add(T,cubes(a,add(a,s)))
    for i,j in product(range(k),repeat=2):
        a[k+i][k+j]=err[i][j]
    a=tuple(map(tuple,a))
    z=add(T,cubes(a,add(a,s)))
    assert all(z[i][j]==0 for i in range(n) for j in range(n) if labels[i]==labels[j])
    p,q=map(diag,zip(*labels))
    R=(a,add(a,s),z,add(z,p),add(z,q),add(z,add(p,q)))
    assert all(X==star(X,block) for X in R) and cubes(*R)==T
    return R

def exceptional(a):
    I=one(2)
    N=((0,1),(0,0))
    Z=((0,0),(a^1,0))
    Q=add(diag([2,2]),N)
    R=(I,add(I,N),Z,add(Z,I),add(Z,Q),add(Z,add(I,Q)))
    assert all(X==star(X,2) for X in R)
    assert cubes(*R)==diag([a,a])
    return R

def eliminate(vector,piv):
    for i in range(len(vector)):
        a=vector[i]
        if not a: continue
        if i not in piv:
            piv[i]=tuple(m[m[a][a]][b] for b in vector)
            return
        vector=tuple(b^m[a][c] for b,c in zip(vector,piv[i]))

def derivative(A,B,X):
    AX=mul(A,X)
    return total([mul(A,AX),mul(AX,B),mul(mul(X,B),B)])

def ranktest(roots,others=None,block=1):
    # Symmetric single factors, and full rectangular spaces between distinct factors.
    n=len(roots[0])
    l=n if others is None else len(others[0])
    image={}
    source={}
    pairs=zip(roots,others or roots)
    for A,B in pairs:
        for i,j in product(range(n),range(l)):
            ij=((i,j),) if others else ((i,j),(j,i)) if block==1 else ((i,j),(j^1,i^1))
            X=tuple(tuple(int((a,b) in ij) for b in range(l)) for a in range(n))
            eliminate(sum(X,()),source)
            Y=derivative(A,B,X)
            if others is None: assert star(Y,block)==Y
            eliminate(sum(Y,()),image)
    assert len(image)==len(source)
    return len(image)

def test():
    rng=Random(2121)
    for k in (2,3):
        count=0
        for T in symmetric(k):
            construct(T,1)
            count+=1
        print(f'symmetric order {k}: {count} targets')
    for k in (4,5,6,7):
        for b in (1,2):
            n=k*b
            for _ in range(32):
                A=[[rng.randrange(4) for j in range(n)] for i in range(n)]
                T=tuple(tuple(A[min(i^(b-1),j)][max(i^(b-1),j)] for j in range(n)) for i in range(n))
                construct(T,b)
    print('symmetric and symplectic, four to seven blocks: 256 seeded targets')
    E=exceptional(2)
    F=exceptional(3)
    G=construct(((2,1,0),(1,3,3),(0,3,1)),1)
    H=construct(((1,2,0,2),(0,1,0,3),(3,2,0,2),(0,0,1,0)),2)
    print('derivative ranks within factors:',ranktest(E,block=2),ranktest(G),ranktest(H,block=2))
    print('derivative ranks between factors:',ranktest(E,F),ranktest(E,G),ranktest(E,H),ranktest(G,H))
    # In the full hyperbolic plane, two cubes cannot supply a primitive scalar.
    C=[power3(((a,b),(c,a))) for a,b,c in product(range(4),repeat=3)]
    assert diag([2,2]) not in {add(x,y) for x,y in product(C,repeat=2)}
    assert any(add(diag([2,2]),z) in {add(x,y) for x,y in product(C,repeat=2)} for z in C)
    print('full hyperbolic plane: primitive scalar needs exactly three cubes')

if __name__=='__main__': test()
