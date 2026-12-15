"""Inevitable intersections, Toeplitz libraries and small erased tests."""
from itertools import product,combinations
from math import comb
from functools import reduce
from operator import xor

def subsets(b):
    return range(1<<b)

def low(s):
    return [1<<i for i in range(s.bit_length()) if s>>i&1]

def minors(pool):
    return {i for i in pool if all(j==i or j&i!=j for j in pool)}

def toeplitz(r,b):
    for data in range(1<<(b+r-1)):
        yield tuple((data>>i)&((1<<r)-1) for i in range(b))

def image(M, w):
    return reduce(xor,(x for i,x in enumerate(M) if (w>>i)&1),0)

def transpose(M, y):
    return sum(((y&x).bit_count()%2)<<i for i,x in enumerate(M))

def systems(r,b):
    full=(1<<b)-1
    total=classes=inclusive=lists=0
    counts=[0]*(1<<r)
    for M in toeplitz(r,b):
        Z=[transpose(M,y)for y in subsets(r)]
        anti=len(minors(Z[1:]))==2**r-1
        classes+=anti
        table=[image(M,w)for w in subsets(b)]
        for i in table[1:]:counts[i]+=1
        for v in range(1,1<<r):
            total+=1
            X={x for x in subsets(b) if table[x]==v}
            Y={Z[y] for y in subsets(r) if (y&v).bit_count()%2}
            A,B=minors(X),minors(Y)
            if anti:assert len(B)==1<<(r-1)
            for x,z in product(X,Y):
                assert (x&z).bit_count()%2==1
                for mask in range(1,b):
                    u=x&z
                    k=(1<<mask)-1
                    assert ((u&k).bit_count()^(u&(full^k)).bit_count())&1
            for x in X:
                dep=any(not (w&~x) and table[w]==0 for w in range(1,1<<b))
                assert dep==(x not in A)
            for S in subsets(b):
                left=any(x&S==x for x in A)
                right=any(z&S==0 for z in B)
                assert left!=right
                assert left==(v in {table[w]for w in subsets(b)if w&S==w})
                inclusive+=1
            lists+=len(A)+len(B)
    assert min(counts)==max(counts)>0
    print('Toeplitz',r,b,'systems',total,'divisions',inclusive,
          'minimal entries',lists,'antichain matrices',classes)

def erased():
    # Three rows and two symbols, two requests. Independent formulations by
    # compatible group records, by a clique on leaves and by explicit support.
    rows, Q, r, demand=3,2,2,2
    b=Q*rows
    def descriptions(M,v):
        partial={(0,0):{0}}
        for i in range(rows):
            steps={}
            for (old,m),masks in partial.items():
                for j in (None,0,1):
                    loc=0 if j is None else 1<<(i*Q+j)
                    state=(old^image(M,loc),m+int(loc!=0))
                    steps.setdefault(state,set()).update(mask|loc for mask in masks)
            partial=steps
        return partial.get((v,demand),set())
    n=g=0
    for M in toeplitz(r,b):
        for v in range(1,1<<r):
            words={x for x in subsets(b)if x.bit_count()==demand and image(M,x)==v
                   and max(((x>>(i*Q))&3).bit_count() for i in range(rows))==1}
            assert words==descriptions(M,v)
            for mask in subsets(b):
                if mask.bit_count()*4<3*b:continue
                X={x for x in words if x&mask==x}
                Z=[transpose(M,y)&mask for y in subsets(r) if (v&y).bit_count()%2]
                for x,z in product(X,Z):
                    assert (x&z).bit_count()%2==1
                for x in subsets(b):
                    if x&mask!=x:continue
                    # Distinct leaf colours force the same condition.
                    brute=any(image(M,(1<<i)|(1<<j))==v
                           for i,j in combinations(range(b),2)
                           if i//Q!=j//Q and x>>i&1 and x>>j&1)
                    assert brute==any(w&x==w for w in X)
                n+=1
                g+=bool(X)
    print('Erased word lists',n,'nonempty',g)

def spectra():
    total=0
    for k in range(3,12):
        for a in range(1,k):
            b=k-a
            def num(t,i,j):
                return sum(comb(a-1,p)*comb(b-1,q)
                   for p,q,c in product(range(a),range(b),range(2))
                   if p+q+c==t and p+c<=i and q+c<=j)
            for s in range(1,k-1):
                biggest=0
                for i in range(a):
                    for j in range(b):
                        coord=sum(comb(a,p)*comb(b,q)for p in range(i+1)for q in range(j+1)if p+q==s)
                        actual=num(s-1,i,j)+num(s,i,j)-coord
                        assert actual==int(i+j+1==s)*comb(a-1,i)*comb(b-1,j)
                        biggest=max(biggest,actual)
                        total+=1
                if s>1:assert biggest>=max(a,b)-1
                if s==2:assert biggest==max(a,b)-1
    print('Exterior flag intersections',total)

if __name__=='__main__':
    for r,b in [(2,4),(2,7),(3,5)]:
        systems(r,b)
    erased()
    spectra()
