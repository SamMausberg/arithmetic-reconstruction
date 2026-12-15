"""Small independent checks of extension penalties, local distances and the basis count."""
from itertools import product
from collections import Counter

def abelian(p,m,d):
    # Normal form x0,x1,x2,a0,a1,a2. Eliminate the last relation first.
    u, v = p**m,p**(m+d)
    def reduce(x):
        a,b,c,r,s,t=x
        q,c=divmod(c,u)
        qa,a=divmod(a-q*u,v)
        qb,b=divmod(b-q*u,v)
        return a,b,c,(r-qb)%u,(s+qa)%u,(t-qa+qb)%u
    def add(x,y):
        return reduce(tuple(a+b for a,b in zip(x,y)))
    def mul(x,n):
        return reduce(tuple(a*n for a in x))
    def generated(gens):
        ans = {(0,)*6}
        for a in gens:
            H=set(ans); x=a
            while x not in H:
                ans.update(add(y,x) for y in H)
                x=add(x,a)
        return frozenset(ans)
    def sum2(A,B):
        return {add(x,y) for x in A for y in B}
    E=[reduce(tuple(int(i==j) for i in range(6))) for j in range(6)]
    M=generated(E)
    assert len(M)==p**(6*m+2*d)
    X=[generated([E[i], E[(i+1)%3+3],E[(i+2)%3+3]]) for i in range(3)]
    high={mul(x,u) for x in M}
    for i in range(3):
        A,B,C=X[i],X[(i+1)%3],X[(i+2)%3]
        assert len(A)==p**(3*m+d)
        assert B&C == generated([E[i+3]])
        assert len(A&B&C)==len(high & B & C)==1
        assert len(sum2(B,C))==p**(5*m+2*d)
        assert len(A & sum2(B,C))==p**d*len(sum2(A&B,A&C))
        assert mul(E[i],p**(2*m+d))==(0,)*6
        assert mul(E[i],p**(2*m+d-1))!=(0,)*6
    def compatible(L,B,C):
        return L&sum2(B,C)==sum2(L&B,L&C)
    assert compatible(sum2(X[0]&X[1],X[0]&X[2]),X[1],X[2])
    # Every unit edit changes exactly one member to an index-p subgroup
    # or index-p overgroup. Check the orbit representative for cyclic relabelling.
    if (m,d)==(1,1):
        A,B,C=X
        gens=[E[0],E[4],E[5]]
        near=set()
        for linear in product(range(p),repeat=3):
            if not any(linear):
                continue
            k=next(j for j in range(3) if linear[j])
            inv=pow(linear[k],-1,p)
            near.add(generated([mul(gens[k],p)]+
                [add(gens[j],mul(gens[k],-linear[j]*inv)) for j in range(3) if j!=k]))
        for x in M-A:
            if mul(x,p) in A:
                near.add(generated(gens+[x]))
        near.discard(A)
        assert all(len(L)==p*len(A) or len(A)==p*len(L) for L in near)
        assert all(not compatible(L,B,C) for L in near)
        print('p =',p,'order',len(M),'unit edits rejected over the three cyclic positions',3*len(near))

def nearest(rows,n):
    # No check-matrix formula is used here. Enumerate every word, then
    # count the words in each coordinate selection by the subset transform.
    words=[0]
    for v in rows:
        words.extend([x^v for x in words])
    assert len(words)==len(set(words))
    counts=[0]*(1<<n)
    for w in words: counts[w]=1
    for i in range(n):
        bit=1<<i
        for s in range(0,len(counts),2*bit):
            for j in range(s,s+bit):
                counts[j+bit]+=counts[j]
    assert all(k and k&(k-1)==0 for k in counts)
    prices=[len(rows)+s.bit_count()-2*(k.bit_length()-1) for s,k in enumerate(counts)]
    least=min(prices)
    return least,[s for s,x in enumerate(prices) if x==least]

def price_tests():
    # W is bits 0,1,2. Three variables occupy 3,4,5. c axes 6--9, f axes 10,11.
    def rows(r,s):
        return [(1<<i)^24^r for i in (6,7)]+[(1<<i)^40^s for i in (8,9)]
    u=6
    tally=Counter()
    for z,y,b,l in product(range(2),(0,2,4,6),range(2),range(2)):
        K=rows(z^y^(b*u),z^l)+[7,3072^u]
        cost,opts=nearest(K,12)
        assert (cost==5)==(y==(z^b)*u and z==l)
        tally[cost]+=1
    print('distinguished label, minimum prices over independent basis choices',sorted(tally.items()))
    for r,s in product((0,2,4,6),repeat=2):
        cost,opts=nearest(rows(r,s)+[3072^u],12)
        assert (cost==4)==(r==s==0)
    for r,s in product(range(2),repeat=2):
        cost,opts=nearest(rows(r,s),10)
        assert cost==3+int(bool(r|s))
    for r in (0,1):
        cost,_=nearest([8^16^r,8^32^r],6)
        assert cost==1+r
    # Check the actual linear transposition and all possibilities for the omitted label.
    def switch(x):
        return x ^ (64^128^6) if ((x>>6)^(x>>7))&1 else x
    for b in (0,1):
        assert set(map(switch,rows(u*b,0)))==set(rows(u*(1-b),0))
    for R in range(1,65):
        for j in range(1,R+1):
            y=[u*int(i<=j) for i in range(1,R+1)]+[0]
            assert [i+1 for i in range(R) if y[i]!=y[i+1]]==[j]
    # A concrete verifier b AND h, including fixed zero, honest gate z, and output.
    for b in range(2):
        total=0
        for h,z,zero in product(range(2),repeat=3):
            T=[(1-b,1-h,z),(1-z,b,zero),(1-z,h,zero)]
            nbad=sum(x==y for T0 in T for x,y in zip(T0,T0[1:]+T0[:1]))
            if nbad+zero+1-z==3:
                total+=2**nbad
                assert z==b*h
        assert total==b*8
        print('AND verifier, public bit',b,'core bases at the lower price',total)
    print('binary and unary prices, involutions, all omissions on paths of lengths 1 through 64 verified')

if __name__=='__main__':
    for p,m,d in [(2,0,2),(2,1,1),(2,1,2),(3,1,1)]:
        abelian(p,m,d)
    price_tests()
