"""Submodular discrepancy, periodic orders and the binary pair obstruction."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
from random import Random

def rank(cols):
    piv = {}
    for x in cols:
        while x:
            j = x.bit_length()
            if j not in piv:
                piv[j] = x
                break
            x ^= piv[j]
    return len(piv)

def ideal(vals, n):
    full = (1<<n)-1
    a, freq = 0, [None]*n
    while a != full:
        t = [x for x in range(full+1) if x != a and a&x == a]
        rate = lambda x:F(vals[x]-vals[a], (x^a).bit_count())
        u = min(map(rate,t))
        b = max((x for x in t if rate(x) == u),key=int.bit_count)
        assert all(b&x == x for x in t if rate(x) == u)
        for j in range(n):
            if (a^b)>>j&1: freq[j]=u
        a = b
    return freq

def check(load, freq, t, delta):
    n=len(freq)
    z=sorted((load[i]-t*freq[i] for i in range(n)),reverse=True)
    s=0
    for i,x in enumerate(z,1):
        s+=x
        assert 0<=s<=F(delta*i*(n-i),2)
    assert s==0

def greedy_binary(n,cols,passes,rand):
    f = [rank(cols[i] for i in range(n) if mask>>i&1) for mask in range(1<<n)]
    freq = ideal(f,n)
    load = [0]*n
    for t in range(1,passes+1):
        m=0
        for i in sorted(range(n),key=lambda i:(load[i],rand.random())):
            after=m|(1<<i)
            load[i]+=f[after]-f[m]
            m=after
        check(load,freq,t,1)

def peel(n,edges,passes,rand):
    full = (1<<n)-1
    # An arbitrary signed modular part also tests negative ideal slopes.
    c = [rand.randint(-6,6) for i in range(n)]
    h = [sum(w for t,w in edges if t&mask==t)+sum(x for i,x in enumerate(c) if mask>>i&1)
            for mask in range(full+1)]
    freq=ideal([h[full]-h[full^i] for i in range(full+1)],n)
    delta=max(h[full]-h[full^(1<<i)]-h[1<<i] for i in range(n))
    load=[0]*n
    for t in range(1,passes+1):
        mask=full
        while mask:
            def cost(i):return load[i]+h[mask]-h[mask^(1<<i)]
            j=min((i for i in range(n) if mask>>i&1),key=lambda i:(cost(i),rand.random()))
            load[j]=cost(j)
            mask ^= 1<<j
        check(load,freq,t,delta)

def window(u,i,k):
    return [u[j%len(u)] for j in range(i,i+k)]

def example():
    pairs=[(1,2),(4,8),(1,14),(4,7),(6,10)]
    tables=[]
    for i in range(5):
        left,middle,right=window(pairs,i,3)
        assert rank(left+middle)==4
        tables.append([(a,b)for a,b in product(range(2),repeat=2)
                   if rank([left[1-a],*middle,right[b]])==4])
    assert tables==[[(0,0),(1,1)]]*3+[[(0,1),(1,0)],[(0,0),(1,1)]]
    for choice in product(range(2),repeat=5):
        ordered=[p[(a+x)%2]for a,p in zip(choice,pairs)for x in range(2)]
        assert min(rank(window(ordered,i,4)) for i in range(10))<4
    alt=[1,2,4,8,1,10,7,4,6,14]
    assert min(rank(window(alt,i,4)) for i in range(10))==4
    # Read the five pair bases in steps of two. Test greediness at each time
    # by enumerating ALL bases, independently of the rounding theorem.
    bases=[I for I in combinations(range(10),4) if rank(pairs[i//2][i%2]for i in I)==4]
    for sign in [-1,1]:
        for offset in range(5):
            count=[0]*10
            for t in range(40):
                s=(offset+2*sign*t)%5
                cur=tuple(i for i in range(10)if i//2 in {s,(s+1)%5})
                assert cur in bases
                assert sum(count[i] for i in cur)==min(sum(count[i]for i in I)for I in bases)
                for i in cur:count[i]+=1
                assert all(abs(5*x-2*(t+1))<5 for x in count)
    return len(bases)

def rounding():
    cases=0
    for b in range(2,24):
        for a in range(1,b):
            if gcd(a,b)>1:continue
            counts=[0]*b
            for s in range(2*b+1):
                for c in range(b):
                    counts[c]+=int((s*a-c)%b<a)
                    assert abs(counts[c]*b-(s+1)*a)<b
                    cases+=1
    return cases

if __name__=='__main__':
    rand=Random(1610)
    for n in range(2,9):
        for rep in range(22):
            greedy_binary(n,[rand.randrange(1<<rand.randint(1,4)) for i in range(n)],80,rand)
            peel(n,[(rand.randint(1,(1<<n)-1),rand.randint(1,7))for _ in range(2*n)],80,rand)
    print("Binary matroids and weighted supermodular peeling,",7*22*80*2,"passes")
    print("Cyclic rounding, coprime periods through 23,",rounding(),"comparisons")
    print("Pair obstruction, 32 orders fail, released order works,",example(),"bases in the greedy comparison")

