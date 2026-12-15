"""Test M 15.3 on all P <= C <= (Z/p^N)^n in small sizes, u=p."""
from itertools import product
from projections import experiment


def check(p,n,N):
    mod=p**N
    zero=(0,)*n
    def plus(S,T):return frozenset(tuple((a+b)%mod for a,b in zip(x,y)) for x in S for y in T)
    def mul(x,i):return tuple((p**i*a)%mod for a in x)
    def ell(S):
        d=0
        while p**d<len(S):d+=1
        assert p**d==len(S)
        return d
    def lists(H):
        return [sum(int(H[j]-H[j+1]>=i) for j in range(N)) for i in range(n,0,-1)]
    def norm2(x): return sum(i*i for i in x)

    subs=[]
    experiment(p,n,N,subs.append)
    count=sharp=0
    for C in subs:
        A=[frozenset(mul(x,i) for x in C) for i in range(N+1)]
        B=[frozenset(x for x in C if mul(x,i)==zero) for i in range(N+1)]
        c=lists(list(map(ell,A)))
        def pair(P):
            return (lists([ell(U)-ell(U&P) for U in A]),
                    lists([ell(P)-ell(U&P) for U in B]))
        for P in subs:
            if not P<=C:continue
            a,b=pair(P)
            dst=frozenset([zero])
            for x,y in zip(a,b):dst=plus(dst,A[x]&B[y])
            inv=C
            for x,y in zip(a+[N],[0]+b):inv&=plus(A[x],B[y])
            assert inv==dst
            d,e=pair(dst)
            assert all(x+y==z and abs(i-x)+abs(j-y)==abs(i+j-z)
                       for i,j,x,y,z in zip(a,b,d,e,c))
            D=ell(P)+ell(dst)-2*ell(P&dst)
            gap=norm2([i+j for i,j in zip(a,b)])-norm2(c)
            assert 2*D<=gap
            sharp+=int(2*D==gap and D>0)
            count+=1
    print(f'p={p} n={n} depth={N} nested pairs={count} sharp positive={sharp}',flush=True)


for case in ((2,2,3),(3,2,2),(2,3,2),(2,3,3)):
    check(*case)
