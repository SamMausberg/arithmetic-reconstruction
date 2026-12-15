"""Exact checks on Section Two tests, the cofactor argument and Taylor ranks.

No third-party imports. Run python3 check.py. Each pair in the first
example is checked by a polynomial contradiction valid over every
extension of the rationals, and a triple is explicitly exhibited.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

def solve(matrix, targets):
    a = [list(map(Q, row))+[Q(t)] for row, t in zip(matrix, targets)]
    n = len(a[0])-1
    pivots = []
    for j in range(n):
        i = len(pivots)
        h = next((h for h in range(i, len(a)) if a[h][j]), None)
        if h is None:
            continue
        a[i], a[h] = a[h], a[i]
        a[i] = [z/a[i][j] for z in a[i]]
        for h, row in enumerate(a):
            if h != i and row[j]:
                a[h] = [u-row[j]*v for u,v in zip(row,a[i])]
        pivots.append(j)
    assert all(not row[-1] for row in a[len(pivots):])
    # Try successive powers of one integer parameter on the free columns.
    for x in range(1, 201):
        answer = [Q(x)**j if j not in pivots else Q(0) for j in range(n)]
        for i,j in enumerate(pivots):
            answer[j] = a[i][-1] - sum(t*z for t,z in zip(answer,a[i]))
        yield answer

def rank_mod(matrix, p):
    a = [[x % p for x in row] for row in matrix]
    i = 0
    for j in range(len(a[0])):
        h = next((h for h in range(i, len(a)) if a[h][j]), None)
        if h is None:
            continue
        a[i], a[h] = a[h], a[i]
        inv = pow(a[i][j], -1, p)
        for h in range(i+1, len(a)):
            q = a[h][j] * inv % p
            if q:
                a[h] = [(u-q*v) % p for u,v in zip(a[h],a[i])]
        i += 1
    return i

def pair():
    rows = range(1,5)
    cells = list(product(rows,repeat=2))
    rects = []
    for (a,b),(i,j) in product(combinations(rows,2),repeat=2):
        rects.append(((a,i),(b,j),(a,j),(b,i)))
    M = {i:Q(1,sum(i)-1) for i in cells}
    def val(R, data):
        i,j,k,l = R
        return data[i]*data[j]-data[k]*data[l]
    def deriv(R, i):
        if i not in R:
            return Q(0)
        u = R.index(i)
        return (1 if u < 2 else -1)*M[R[u ^ 1]]
    def fit(fixed, allowed, e, gradient):
        def entry(i, R):
            return val(R,M) if i is None else deriv(R,i)
        equations = [None]+cells
        matrix = [[entry(i,R) for R in allowed] for i in equations]
        targets = [Q(e if i is None else gradient.get(i, 0)) -
                   sum(c*entry(i,R) for R,c in fixed.items()) for i in equations]
        for ans in solve(matrix, targets):
            yield fixed | dict(zip(allowed,ans))

    C = [(1,1),(1,2)]
    b = (2,3)
    g = {i:-1/M[i] for i in C} | {b:2/M[b]}
    active = set(g)
    cross = {R:-g[R[0]]*g[b] for R in rects if R[0] in C and R[1]==b}
    reserved = [R for R in rects if set(C)<=set(R) and R[1][0] in (3,4)]
    inactive = [R for R in rects if active.isdisjoint(R)]
    free = [R for R in rects if R not in reserved and R not in cross]
    G = next(H for H in fit(cross,free,0,g) if all(H[R] for R in inactive))
    F = next(fit({R:c for R,c in G.items() if b in R},inactive+reserved,1,{b:g[b]}))

    # Re-expand both resulting polynomials at M, ignoring their construction.
    def value(H, Z):
        return sum(c*val(R,Z) for R,c in H.items())
    def coeff(H, i, j):
        return sum((1 if u < 2 else -1)*c for R,c in H.items()
                   for u in range(4) if R[u]==i and R[u^1]==j)
    def linear(H, i):
        return sum(deriv(R,i)*c for R,c in H.items())
    assert (value(F,M),value(G,M))==(1,0)
    assert all(linear(G,i)==g.get(i,0) for i in cells)
    assert all(linear(F,i)==(g[b] if i==b else 0) for i in cells)
    count = 0
    for i,j in combinations(cells,2):
        f_i,f_j,f_ij = linear(F,i),linear(F,j),coeff(F,i,j)
        g_i,g_j,g_ij = linear(G,i),linear(G,j),coeff(G,i,j)
        if not g_i and not g_j:
            # Either F is identically one or G forces xy=0.
            assert not f_i and not f_j and (g_ij or not f_ij)
        elif not g_i or not g_j:
            # G forces the active change zero, or F-LG=1.
            t = (f_i+f_j)/(g_i+g_j)
            assert t*g_i==f_i and t*g_j==f_j
            assert not g_ij or f_ij==t*g_ij
        elif not f_i and not f_j:
            assert not f_ij
        else:
            # In units x=g_i X_i, y=g_j X_j the equations are
            # 1+y-xy=0, x+y-xy=0 up to interchange.
            assert {f_i/g_i,f_j/g_j}=={0,1}
            assert f_ij==g_ij==-g_i*g_j
        count += 1
    Z = M.copy()
    Z[1,1] += 1/g[1,1]
    Z[1,3] += 1
    Z[2,1] -= 1/(g[1,1]*g[b])
    assert value(F,Z)==value(G,Z)==0
    print('Hilbert 4x4, order two:',count,'pairs resisted over Qbar, one triple kills')

def cofactor():
    # Last case of the cofactor argument. This specializes R at t=0
    # after cancelling a factor t from yz/(xu), so the reductions work
    # in every characteristic. Also evaluate the determinants at t=2.
    pairs = [(i,j) for i,j in product(range(3),repeat=2) if i!=j]
    for choices in product((0,1),repeat=6):
        for t in (0,2):
            mat = []
            for (i,j),bit in zip(pairs,choices):
                k = 3-i-j
                row = [0]*6
                row[pairs.index((i,j))] = 1
                row[pairs.index((k,j))] = -t**(1+bit)
                row[pairs.index((i,k))] = -t**(2-bit)
                mat.append(row)
            if t==0:
                assert all(mat[i][j]==int(i==j) for i,j in product(range(6),repeat=2))
            else:
                assert rank_mod(mat,1000003)==6
    print('Cofactors: 64 possible specializations all reduce to the identity')

def jets():
    # M=I. Compute the inclusion matrices directly, including
    # the cases beyond the stable range and prime divisors of d.
    total = 0
    for n in range(1,8):
        for d in range(1,n+1):
            for p in (2,3,5,7):
                ranks = [0]*(d+1)
                single = [0]*(d+1)
                for l in range(min(d,n-d)+1):
                    m=n-2*l
                    k=d-l
                    copies=comb(n,l)*comb(n-l,l)
                    cols=[set(B) for B in combinations(range(m),k)]
                    stacked=[]
                    for a in range(k+1):
                        layer=[[int(set(A)<=B) for B in cols] for A in combinations(range(m),a)]
                        stacked+=layer
                        ranks[l+a]+=copies*rank_mod(stacked,p)
                        single[l+a]+=copies*rank_mod(layer,p)
                for s in range(d+1):
                    assert ranks[s]==comb(n,min(s,d,n-d))**2
                    if s<=min(d,n-d):
                        expected=sum(comb(n,j)**2-(comb(n,j-1)**2 if j else 0)
                                     for j in range(s+1) if comb(d-j,s-j)%p)
                        assert single[s]==expected
                    total+=1
    print('Taylor maps:',total,'stacked ranks and all stable single ranks agree')

if __name__=='__main__':
    pair()
    cofactor()
    jets()
