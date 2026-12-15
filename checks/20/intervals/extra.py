"""Checks on the lifting orders, the six-block examples and the graph reduction."""
from checks import *
from functools import reduce
from operator import xor

def jordan():
    trials=0
    for a in range(1,14):
        # Truncation of B(1+z) mod z^j over F2. Check all orders directly
        # from the rank of the linear system on the power series coefficients.
        n=3*a
        F=[]
        G=[]
        for i in range(a):
            F.extend([(1<<(i+a))|(1<<(i+2*a)),(1<<i)|(1<<(i+2*a)),
                      (1<<i)|(1<<(i+a))|((1<<(i+a+1)) if i+1<a else 0)])
            G.extend([0,0,1<<i])
        rows=[]
        for j in range(1,a+3):
            rows.extend((x<<(n*(j-1))) | ((y<<(n*(j-2))) if j>=2 else 0)
                        for x,y in zip(F,G))
            null=n*j-len(basis(rows))
            assert null==min(a,j)
            trials+=1
    print(trials,"truncations of Jordan examples of orders 1 to 13 over F2 checked.")

def tensor():
    # Squared interval of p. 2 in the supplied note
    e=[[int(i==j) for i in range(3)] for j in range(3)]
    pairs=list(combinations(range(3),2))
    def tensor(x,y):return [a*b for a in x for b in y]
    def diff(i,j):return [a-b for a,b in zip(e[i],e[j])]
    sq=[tensor(diff(i,j),diff(i,j)) for i,j in pairs]
    axes=[tensor(v,v) for v in e]+[tensor(e[i],e[j]) for i,j in pairs]+sq
    assert rank(axes,3)==9
    assert all(sum(x)%3==2 for x in zip(*sq))
    for i in range(3):
        sub=[v for v in axes if all(not v[3*j+l] for j,l in product(range(3),repeat=2) if j==i or l==i)]
        assert len(sub)==rank(sub,3)==4
    print("F3 squared interval: 9 basis vectors, 4 per squared plane, 3 for the variable space.")
    for p,w in [(3,(0,1,-1,-1,1,0)), (7,(0,1,2,3,4,6)), (11,(0,1,2,3,5,4))]:
        def rank2(a,b,c,d):return 2 if (a*d-b*c)%p else int(any(t%p for t in (a,b,c,d)))
        def cost(z):
            a,b,c,d=z
            return sum(rank2(a-i,b,c,d-i) for i in w)
        ans=min(cost(z) for z in product(range(p),repeat=4))
        assert ans==(8 if p==3 else 10)
        print("F%d, rank median over all %d shifts of size two: %d"%(p,p**4,ans))
    # Check polynomial potential identity for arbitrary d by polynomial arithmetic.
    # After clearing 1-2x, compare 8(1-p)+5(1-x)(1-4x) with 5-x+4x^2.
    assert (5,8*3-5*5,-8*2+5*4)==(5,-1,4)

def lift():
    # Directly construct a full basis over F5 on the path 0--1--2--3.
    # For a faster independent check, use integers reduced mod 5 at each step.
    p=5
    n=4
    d=1+2*n
    N=2*d+d*d
    adj={(i,j) for i in range(n) for j in range(n) if abs(i-j)==1}
    def dot5(u,v):return sum(x*y for x,y in zip(u,v))%p
    def diag(n,i):return [int(j==i) for j in range(n)]
    def trans(A):return [list(r) for r in zip(*A)]
    def mm(A,B):return [[dot5(x,y) for y in trans(B)] for x in A]
    def inv(A):
        n=len(A)
        B=[u+diag(n,i) for i,u in enumerate(A)]
        for j in range(n):
            k=next(i for i in range(j,n) if B[i][j]%p)
            B[k],B[j]=B[j],B[k]
            z=pow(B[j][j],-1,p)
            B[j]=[x*z%p for x in B[j]]
            for i in range(n):
                if i!=j and B[i][j]:
                    z=B[i][j]
                    B[i]=[(x-z*y)%p for x,y in zip(B[i],B[j])]
        return [r[n:] for r in B]
    def evalform(i,a):
        if a<2:return diag(d,1+i*2+a)
        return [int(j==0)-int(j in [1+i*2,2+i*2]) for j in range(d)]
    def word(c):return [1]+[int(color==j) for color in c for j in (0,1)]
    def rules():
        for i,j,a,b in product(range(n),range(n),range(3),range(3)):
            if (i==j and a!=b) or ((i,j) in adj and a==b):
                yield evalform(i,a),evalform(j,b)
    rs=list(rules())
    terms=[]
    for perm in permutations(range(3)):
        v=word([perm[i%2] for i in range(n)])
        terms.append((v,v))
    for i,j in permutations(range(n),2):
        if (i,j) in adj:continue
        for a,b in product(range(2),repeat=2):
            k,l=1+i*2+a,1+j*2+b
            diff=(4-sum(x[k]*y[l] for x,y in terms))%5
            if diff:terms.append((diag(d,k),[v*diff for v in diag(d,l)]))
    assert all(dot5(x,u)*dot5(y,v)%5==0 for x,y in terms for u,v in rs)
    terms.extend([([0]*d,[0]*d)]*(d*d-len(terms)))
    P=[x for x,y in terms]
    Q=trans([y for x,y in terms])
    M=mm(Q,P)
    assert M[0][0]==1 and all(dot5(v,[dot5(r,u) for r in M])==0 for u,v in rs)
    # New basis via coordinates (r,s,t) of orders d,d,d^2.
    # Given original (u,z,w), encode (u,z-Qw,Pu+w).
    # The inverse is u=r, w=t-Pr, z=s+Qt-Mr.
    A=[diag(N,i) for i in range(d)]
    A+=[[0]*d+diag(d,i)+[-x for x in Q[i]] for i in range(d)]
    A+=[P[i]+[0]*d+diag(d*d,i) for i in range(d*d)]
    B=inv(A)
    assert mm(A,B)==[diag(N,i) for i in range(N)]
    pi=[M[i]+diag(d,i)+[0]*(d*d) for i in range(d)]
    X=[x[:d] for x in A]
    Y=trans(mm(pi,B))
    assert all(dot5(x,u)*dot5(y,v)%5==0 for x,y in zip(X,Y) for u,v in rs)
    colours=[]
    for x,y in zip(X,Y):
        if x[0]*y[0]%5:
            cols=[next(a for a in range(3) if dot5(evalform(i,a),x)) for i in range(n)]
            assert all(cols[i]!=cols[j] for i,j in adj)
            colours.append(cols)
    assert colours
    print("F5 path lift: verified inverse matrices of order",N,"and",len(rs)*N,"term-label conditions. Extracted a colouring.")

if __name__=="__main__":
    jordan()
    tensor()
    lift()
