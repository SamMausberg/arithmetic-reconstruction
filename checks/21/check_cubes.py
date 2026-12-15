"""Compare the F4 spans in Appendix U by exact enumeration."""
from itertools import product, combinations, combinations_with_replacement

# a + b omega encoded as a + 2b. Here omega^2 + omega + 1 = 0.
def mul(x,y):
    a,b = x & 1,x >> 1
    c,d = y & 1,y >> 1
    return ((a*c ^ b*d) | ((a*d ^ b*c ^ b*d)<<1))
m=[[mul(x,y) for y in range(4)] for x in range(4)]

def dot(x,y):
    z=0
    for a,b in zip(x,y): z ^= m[a][b]
    return z

def transpose(A):
    return tuple(zip(*A))

def times(A,B):
    BT=transpose(B)
    return tuple(tuple(dot(a,b) for b in BT) for a in A)

def bar(A):
    return tuple(tuple(m[a][a] for a in row) for row in A)

def plus(A,B):
    return tuple(tuple(a^b for a,b in zip(u,v)) for u,v in zip(A,B))

def one(n):
    return tuple(tuple(int(i==j) for i in range(n)) for j in range(n))

def symmetric(n):
    for x in product(range(4), repeat=n*(n+1)//2):
        rows=[[0]*n for _ in range(n)]
        for (i,j),z in zip(combinations_with_replacement(range(n),2),x):
            rows[i][j]=rows[j][i]=z
        yield tuple(map(tuple,rows))

def basis(S):
    pivots={}
    generators=[]
    for A in S:
        x=sum(A,())
        for i,z in sorted(pivots.items()):
            a=x[i]
            if a: x=tuple(b^m[a][c] for b,c in zip(x,z))
        if any(x):
            i=next(i for i,a in enumerate(x) if a)
            inv=m[x[i]][x[i]]
            pivots[i]=tuple(m[inv][b] for b in x)
            generators.append(A)
    return generators

def check(S,all_y):
    Y=[A for A in S if A in all_y]
    if not Y: return 0
    A=Y[-1]
    AI=bar(A)
    assert times(A,AI)==one(len(A))
    P=[times(B,AI) for B in S]
    C=basis(B for B in P if times(A,bar(B))==times(B,A))
    assert len(C)==len(basis(P))
    cubes=[]
    for k in range(1,4):
        for letters in combinations(C,k):
            v=letters[0]
            for w in letters[1:]: v=plus(v,w)
            cubes.append(times(times(v,v),v))
    U=[times(B,AI) for B in Y]
    r=len(basis(cubes))
    assert r==len(basis(U))==len(basis(U+cubes))
    return 1

def line_conditions(n):
    I=one(n)
    W=[v for v in product(range(4),repeat=n) if any(v)
       and next(a for a in v if a)==1]
    full=list(symmetric(n))
    Y={A for A in full if times(A,bar(A))==I}
    flags=[]
    for v in W:
        target={tuple(m[c][m[a][a]] for a in v) for c in range(4)}
        flags.append([A for A in full if tuple(dot(row,v) for row in A) in target])
    count=check(full,Y)
    for i in range(len(flags)):
        count+=check(flags[i],Y)
        T=set(flags[i])
        for j in range(i):
            count+=check([A for A in flags[j] if A in T],Y)
    print(f'dimension {n}: {count} soluble systems with at most two marked lines')

def failure():
    # Two copies of the binary 2 by 2 matrix with rows (0,1),(1,1)
    S=[]
    for a,b in product(range(4),repeat=2):
        S.append(((a,b,0,0),(b,a^b,0,0),(0,0,a,b),(0,0,b,a^b)))
    Y={A for A in S if times(A,bar(A))==one(4)}
    assert len(Y)==3 and check(S,Y) and len(basis(S))==2 and len(basis(Y))==1
    print('dimension 4: 3 unitary solutions, cube and unitary spans of dimension 1 in dimension 2')

if __name__=='__main__':
    line_conditions(2)
    line_conditions(3)
    failure()
