"""Independent finite checks for the correction to 'Between two arrangements'.
Requires Python 3.8+ and uses only the standard library.
"""
from itertools import combinations, permutations, product


def span(gens, p, n=5):
    S = {(0,) * n}
    for v in gens:
        S = {tuple((a + t*b) % p for a,b in zip(x,v)) for x in S for t in range(p)}
    return S


def plus(A, B, p):
    return {tuple((a+b) % p for a,b in zip(x,y)) for x in A for y in B}


def defect(X, p):
    A, B, C = X
    return A & plus(B,C,p), plus(A & B,A & C,p)


def check_interval(p):
    # Review, first paper, section 2.1.  Coordinates are a,b,c,h,g.
    a,b,c,h,g = list(zip(*[[int(i==j) for i in range(5)] for j in range(5)]))
    L = [span(pair,p) for pair in [
        [(1,0,-1,0,0),(1,0,0,1,0)], [(-1,1,0,0,0),g],
        [(0,-1,1,0,0),(0,0,0,-1,-1)]]]
    U = [span(triple,p) for triple in [[a,c,h],[a,b,g],[b,c,(0,0,0,1,1)]]]
    assert all(X <= Y and len(Y)==len(X)*p for X,Y in zip(L,U))
    assert defect(L,p)[0] <= defect(U,p)[1]
    # Each label has a 1-dimensional gap. Hence there are precisely eight choices.
    ratios = []
    for X in product(*zip(L,U)):
        num,den = defect(X,p)
        ratios.append(len(num)//len(den))
    assert min(ratios)==p
    B = plus(U[0] & U[1],U[0] & U[2],p)
    lhs = plus(L[0],B,p) & plus(plus(L[1],L[2],p),B,p)
    rhs = plus(L[0] & plus(L[1],L[2],p), B,p)
    assert rhs < lhs and (1,0,0,1,0) in lhs-rhs
    print(f'F_{p}: induced map zero, minimum defect 1 among all eight choices. '
          f'Failed equality has {len(lhs)} versus {len(rhs)} elements.')


def sign(perm):
    return (-1)**sum(x>y for i,x in enumerate(perm) for y in perm[i+1:])


def det(A):
    val=0
    for perm in permutations(range(len(A))):
        term=sign(perm)
        for i,j in enumerate(perm):
            term*=A[i][j]
        val+=term
    return val


def rank(A,p):
    A = [[x%p for x in row] for row in A]
    r=0
    for j in range(len(A[0])):
        i=next((i for i in range(r,len(A)) if A[i][j]), None)
        if i is None:
            continue
        A[i],A[r] = A[r],A[i]
        A[r] = [x * pow(A[r][j],-1,p)%p for x in A[r]]
        for i in range(r+1,len(A)):
            A[i]=[(x-A[i][j]*y)%p for x,y in zip(A[i],A[r])]
        r+=1
    return r


def check_pencil():
    # A polynomial of degree at most two, recovered exactly at three arguments.
    def pencil(t):
        return [[0,0,1,0,-1,0],[0,0,0,1,0,-1],[-t,0,0,0,1,0],
                [0,t,0,0,0,-1],[1,1,-1,0,0,0],[0,1,0,-1,0,0]]
    assert [det(pencil(t)) for t in range(3)]==[-1,0,-1]
    assert any(abs(det([row[:j]+row[j+1:] for a,row in enumerate(pencil(1)) if a!=i]))==1
               for i,j in product(range(6),repeat=2))
    print('Pencil: determinant -(t-1)^2 over Z; rank 5 at t=1 over every field.')


def check_four():
    # First paper, section 5.1. Columns describe classes in k^4 / k(1,1,1,1).
    p=11
    edges=list(combinations(range(4),2))
    terms=[]
    for i,j in edges:
        k,l=sorted(set(range(4))-{i,j})
        terms.append([sign([i,j,k,l])*((x==i)-(x==j))*((y==k)-(y==l))
                      for y in range(4) for x in range(4)])
    assert rank(terms,p)==5 and all(sum(col)==0 for col in zip(*terms))
    def cost(weights):
        f=[sum(x*y for x,y in zip(weights,col)) for col in zip(*terms)]
        A=[f[4*i:4*i+4] for i in range(4)]
        assert rank(A,p)==3
        assert all(sum(row)==0 for row in A) and all(sum(col)==0 for col in zip(*A))
        assert all(A[i][i]==0 for i in range(4))
        if weights==(0,1,2,3,5,4):
            assert all(A[i][j]%p != 0 for i in range(4) for j in range(4) if i!=j)
        for size in range(7):
            for subset in combinations(terms,size):
                if subset and rank(subset,p)==rank(subset+(f,),p):
                    return size,det([row[:3] for row in A[:3]])
    assert cost((0,1,2,3,5,4)) == (5,-7)
    assert cost((0,1,-1,-1,1,0))[0]==4
    print('F_11: all subsets of the six directions checked up to first solution. '
          'Distinct weights give cost 5, signed weights give cost 4.')


if __name__ == '__main__':
    for p in (2,3,5):
        check_interval(p)
    check_pencil()
    check_four()
