"""Optimal repair and coordinate factorization of three pairs over a prime field.

Input JSON uses lists of spanning vectors. Default mode requires sum(L)=V and intersection(U)=0.
Use --storage for the observation problem with no span or intersection condition.
Returns optimal intermediate spaces even if the factorization cost is infinite.
All arithmetic is exact. Python 3.10 or newer, standard library.
"""
import json
import sys
import math
from itertools import combinations

def solve(n,p,L,U,storage=False):
    if not isinstance(p,int) or p < 2 or any(p%i==0 for i in range(2,math.isqrt(p)+1)):
        raise ValueError("p must be prime")
    if not isinstance(n,int) or n<1 or len(L)!=3 or len(U)!=3:
        raise ValueError("expected n>=1 and three labels")
    if any(len(v)!=n or not all(isinstance(x,int) for x in v) for B in [*L,*U] for v in B):
        raise ValueError("vectors must have n integer coordinates")
    def elim(rows):
        # Reduced echelon basis, in increasing order of pivots.
        table={}
        for v in rows:
            a=[x%p for x in v]
            for j,b in sorted(table.items()):
                if a[j]: a=[(x-a[j]*y)%p for x,y in zip(a,b)]
            if not any(a): continue
            j=next(i for i,x in enumerate(a) if x)
            w=pow(a[j],-1,p)
            a=[(x*w)%p for x in a]
            for i,b in list(table.items()):
                if b[j]: table[i]=[(x-b[j]*y)%p for x,y in zip(b,a)]
            table[j]=a
        return dict(sorted(table.items()))
    def span(*blocks):
        return list(elim(v for block in blocks for v in block).values())
    def ker(rows,m=n):
        pivots=elim(rows)
        out=[]
        for i in range(m):
            if i not in pivots:
                x=[0]*m
                x[i]=1
                for j,row in pivots.items(): x[j]=(-row[i])%p
                out.append(x)
        return out
    def meet(*blocks):return ker([v for A in blocks for v in ker(A)])
    def dot(a,b):return sum(x*y for x,y in zip(a,b))%p
    def combine(coeff, vectors):
        return [sum(a*v[j] for a,v in zip(coeff,vectors))%p for j in range(n)]
    def inside(x,A):return len(span(A,[x]))==len(A)
    def coordinates(x,A):
        # Free coefficients are set to zero.
        rows=elim([list(v)+[z] for v,z in zip(zip(*A),x)]) if A else {}
        if len(A) in rows or (not A and any(x)):
            raise ArithmeticError("inconsistent coordinate equations")
        return [rows[j][-1] if j in rows else 0 for j in range(len(A))]
    L=[span(A) for A in L]
    U=[span(A) for A in U]
    if any(span(A,B)!=B for A,B in zip(L,U)):
        raise ValueError("each L_i must be contained in U_i")
    common=meet(*U)
    if storage:
        L=[span(A,common) for A in L]
    elif len(span(*L))!=n or common:
        raise ValueError("factorization mode requires sum L_i=V and intersection U_i=0")

    # Apply the domain form of the second Wong sequence to the two matchings.
    # N_i lives in L_i. The map out of L_i along D uses row i+1,
    # whose E-source is L_{i+2}. Inverse image in the quotient is a sum.
    N=[[],[],[]]
    steps=0
    while True:
        new=[meet(L[i],span(U[(i+1)%3],N[(i+2)%3])) for i in range(3)]
        if new==N: break
        N=new
        steps+=1
        assert steps<=sum(map(len,L))
    W=span(*N)
    Y=[span(A,meet(W,B)) for A,B in zip(L,U)]
    if storage:
        cells=[]
        reads=[[],[],[]]
        def append_cell(v,readers):
            for i in readers:reads[i].append(len(cells))
            cells.append(v)
        for i,j in combinations(range(3),2):
            block=common.copy()
            for x in meet(Y[i],Y[j]):
                if not inside(x,block):
                    block.append(x)
                    append_cell(x,[i,j])
        for i in range(3):
            block=common+[cells[j] for j in reads[i]]
            for x in Y[i]:
                if not inside(x,block):
                    block.append(x)
                    append_cell(x,[i])
            assert len(block)==len(Y[i]) and span(block)==Y[i]
            assert span(block,L[i])==Y[i] and span(block,U[i])==U[i]
        bound=sum(len(A)-len(meet(A,W)) for A in L)+sum(len(W)-len(meet(B,W)) for B in U)
        assert len(cells)==bound
        return dict(p=p,n=n,W=W,iterations=steps,generic_rank=bound,
                    free_observations=common,stored_forms=cells,read_indices=reads,Y=Y)
    a=sum(len(A)-len(meet(A,W)) for A in L)-(n-len(W))
    b=sum(len(W)-len(meet(B,W)) for B in U)-len(W)
    def defect(Y):
        return sum(map(len,Y))-n-sum(len(meet(Y[i],Y[j])) for i,j in combinations(range(3),2))
    assert a>=0 and b>=0 and defect(Y)==a+b
    result=dict(p=p,n=n,W=W,iterations=steps,kernel=a,cokernel=b,
                generic_rank=n+a+b,minimum_defect=a+b,Y=Y)
    X=meet(L[0],span(L[1],L[2]))
    def denominator(A):return span(meet(A[0],A[1]),meet(A[0],A[2]))
    T=denominator(U)
    result["induced_rank"]=len(span(T,X))-len(T)
    if result["induced_rank"]:
        result.update(cost="infinite",obstruction=next(x for x in X if not inside(x,T)))
        return result

    # Split surviving lower relations without increasing the minimum.
    # Keep the original W and Y. The factorization may use an enlarged triple.
    Z=Y.copy()
    while True:
        T=denominator(Z)
        x=next((x for x in X if not inside(x,T)),None)
        if x is None:break
        C=meet(U[0],U[1])
        l2=combine(coordinates(x,L[1]+L[2]),L[1])
        u=combine(coordinates(x,C+meet(U[0],U[2])),C)
        v=[(i-j)%p for i,j in zip(u,l2)]
        w=[(i-j)%p for i,j in zip(u,x)]
        before=sum(map(len,Z))
        Z=[span(Z[0],[u,w]),span(Z[1],[u,v]),span(Z[2],[v,w])]
        assert sum(map(len,Z))>before and defect(Z)==a+b
        assert all(span(A,B)==B for A,B in zip(Z,U))

    # Separate copies of the three spaces, identifying pair intersections.
    Q=[]
    S=[[],[],[]]
    for i,j in combinations(range(3),2):
        for x in meet(Z[i],Z[j]):
            S[i].append(len(Q))
            S[j].append(len(Q))
            Q.append(x)
    for i in range(3):
        B=span([Q[j] for j in S[i]])
        for x in Z[i]:
            if not inside(x,B):
                S[i].append(len(Q))
                Q.append(x)
                B=span(B,[x])
        assert B==Z[i]
    c=len(Q)
    assert c==n+a+b
    # The coordinate vectors of the lower generators agree on relations.
    inputs=[]
    encoded=[]
    for A,indices in zip(L,S):
        for x in A:
            y=[0]*c
            for j,t in zip(indices,coordinates(x,[Q[j] for j in indices])):y[j]=t
            inputs.append(x)
            encoded.append(y)
    P=[coordinates(list(row), list(zip(*inputs))) for row in zip(*encoded)]
    for x,y in zip(inputs,encoded):
        assert [dot(row,x) for row in P]==y
    for j in range(n):
        assert combine([row[j] for row in P],Q)==[int(i==j) for i in range(n)]
    for j,row in enumerate(P):
        for A,B in zip(L,U):
            assert not any(dot(row,x) for x in A) or inside(Q[j],B)
    result.update(cost=c,encoding_rows=P,decoding_columns=Q,labels=S,factor_spaces=Z)
    return result

if __name__=="__main__":
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--storage",action="store_true",help="solve the observation problem of Theorem 6")
    ap.add_argument("file",help="JSON file with n, p, L and U")
    args=ap.parse_args()
    with open(args.file,encoding="utf8") as src:
        print(json.dumps(solve(**json.load(src),storage=args.storage),indent=2))
