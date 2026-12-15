"""Exact rational tests of the disjoint-minor localization.

The derivatives are taken directly in off-diagonal coordinates, without
using the pivot formulas. The last example lies on P != 0 but outside
the smaller open set on which the selected list generates.
"""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from random import Random


def tr(A):
    return list(zip(*A))


def mul(A, B):
    return [[sum(x*y for x,y in zip(row,col)) for col in tr(B)] for row in A]


def add(A, B):
    return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]


def det(A):
    T = [list(map(F,row)) for row in A]
    d = F(1)
    for i in range(len(T)):
        j = next((j for j in range(i,len(T)) if T[j][i]),None)
        if j is None:
            return F(0)
        if i != j:
            T[i],T[j] = T[j],T[i]
            d = -d
        d *= T[i][i]
        for r in range(i+1,len(T)):
            c = T[r][i]/T[i][i]
            if c:
                T[r] = [x-c*y for x,y in zip(T[r],T[i])]
    return d


def cofactor(A,i,j):
    return (-1)**(i+j)*det([[x for b,x in enumerate(r) if b!=j]
                           for a,r in enumerate(A) if a!=i])


def inv(A):
    d = det(A)
    return [[cofactor(A,j,i)/d for j in range(len(A))] for i in range(len(A))]


def rect(H,R,C):
    return [[H[i][j] for j in C] for i in R]


def replace(S,i,s):
    return S[:i]+[s]+S[i+1:]


def experiment(m,k,rng,exception=False):
    r = range(m)
    p = 2*m+k
    I,J,K = list(r),list(range(m,2*m)),list(range(2*m,p))
    s,t = K[:2]
    def nz():
        return rng.choice([-2,-1,1,2])
    def rand():
        return [[nz() for _ in r] for _ in r]
    Id = [[int(i==j) for j in r] for i in r]
    if exception:
        A,B,mu,lam = Id,[[1,0],[1,1]],[1,-1],[[1,1],[1,0]]
    else:
        R = rand()
        A = add(Id,mul(tr(R),R))
        B = add(rand(),[[5*m*x for x in row] for row in Id])
        mu = [nz() for j in r]
        lam = [[nz() for j in r] for i in K]
        lam[1] = tr(mul(inv(A),mul(B,tr([mu]))))[0]
    # Start with an actual rank-m matrix Z^t A Z.
    Z = Id + tr(mul(inv(A),B)) + lam
    H = mul(mul(Z,A),tr(Z))
    assert all(det(rect(H,replace(I,i,s),J)) for i in r)
    assert all(det(rect(H,I,replace(J,i,t))) for i in r)
    assert det(rect(H,I,J)) == det(B) != 0
    KK = [(I+[i],J+[j]) for i,j in combinations(K,2)]
    IK = [(replace(I,a,s)+[i],J+[a]) for a in r for i in K[1:]]
    def simultaneous(a,b):
        return replace(I,a,s)+[J[b]], replace(J,b,t)+[I[a]]
    both = [simultaneous(a,b) for a in range(m-1) for b in range(a+1)]
    selected = KK + IK + both
    count = (p-m)*(p-m-1)//2 - m
    assert len(selected)==count
    coords = list(combinations(K,2))+[(a,i) for a in r for i in K[1:]]+list(combinations(J,2))
    gradients = []
    for R,C in selected:
        assert not set(R).intersection(C)
        M = rect(H,R,C)
        assert det(M)==0
        gradients.append([cofactor(M,R.index(i),C.index(j)) if i in R and j in C else
                          cofactor(M,R.index(j),C.index(i)) if j in R and i in C else 0
                          for i,j in coords])
    assert bool(det(gradients)) != exception
    # Off the model, perturb each border entry tested in the first two
    # stages. Its coefficient is the determinant of its own pivot.
    for R,C in KK+IK:
        T = [row[:] for row in H]
        i,j = R[-1],C[-1]
        T[i][j] += 3
        T[j][i] += 3
        assert det(rect(T,R,C)) == 3*det(rect(H,R[:-1],C[:-1]))
    # A symmetric error E with E mu = 0 preserves C mu_t. Compare
    # every simultaneous border, including those not selected.
    U = [row[:-1] for row in Id[:-1]] + [[-F(x,mu[-1]) for x in mu[:-1]]]
    S = [[nz() for j in range(m-1)] for i in range(m-1)]
    S = [[1]] if exception else add(S,tr(S))
    E = mul(mul(U,S),tr(U)) if m>1 else [[0]]
    assert mul(E,tr([mu])) == [[0] for _ in r]
    T = [row[:] for row in H]
    for a in r:
        for b in r:
            T[J[a]][J[b]] += E[a][b]
    errors = mul(mul(E,inv(B)),A)
    for a in r:
        for b in r:
            R,C = simultaneous(a,b)
            assert det(rect(T,R,C)) == -det(rect(T,R[:-1],C[:-1]))*errors[b][a]
    if exception:
        assert all(det(rect(T,R,C))==0 for R,C in selected)
        assert det(rect(T,*simultaneous(1,0))) != 0
        print("m=2, p=6, P nonzero, all selected minors vanish, omitted border nonzero")
    else:
        print(f"m={m}, p={p}, selected minors={count}, nonsingular Jacobian minor of order {count}")


if __name__=="__main__":
    rng = Random(1612)
    for m in range(1,5):
        for k in (2,4):
            experiment(m,k,rng)
    experiment(2,2,rng,True)
