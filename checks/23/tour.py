"""Independent finite checks for the tour predicate and its two restrictions."""
from itertools import permutations, combinations
from math import factorial
def tours(n):
    for tail in permutations(range(1,n)):
        cycle=(0,)+tail+(0,)
        yield sum(1<<(i*n+j) for i,j in zip(cycle,cycle[1:]))
def word(t,n):
    # A small balanced injective code. The two algebraic identities hold
    # for any such code, independently of the large-n interpolation bound.
    return (t << (n*n)) | ((1<<(n*n))-1-t)
n=3
ts=list(tours(n))
decisions=0
for graph in range(1<<(n*n)):
    for message in range(1<<(n*n)):
        w=word(message,n)
        count=sum((graph & t)==t and w==word(t,n) for t in ts)
        assert count==int(message in ts and graph&message==message)
        if count:decisions+=1
    assert any(graph&t==t for t in ts)==(sum(graph&t==t for t in ts)>0)
    for p in [2,3,5]:
        for u in range(p):
            s=0
            for t in ts:
                if graph&t!=t:continue
                v=word(t,n)
                val=1
                for j in range(2*n*n):
                    val*=u if (v>>j)&1 else 1-u
                s+=val
            assert (s-sum(graph&t==t for t in ts)*(u*(1-u))**(n*n))%p==0
assert decisions==128
print("Tour and word on three vertices: 262144 Boolean pairs, 128 acceptances")
print("The diagonal specialization agrees over fields of orders 2, 3 and 5")

for n,r in [(5,3),(6,3),(7,4),(8,5)]:
    # Expand vertex r-1 along the path r-1,...,n-1. Disallow the loop
    # after contraction. The allowed graph retains the original labels.
    edges={}
    for i in range(r):
        for j in range(r):
            x,y=(n-1 if i==r-1 else i),j
            edges[x*n+y]=1<<(i*r+j)
    for i in range(r-1,n-1):edges[i*n+i+1]=0
    G=sum(1<<v for v in edges)
    image=[sum(c for e,c in edges.items() if t>>e&1)
           for t in tours(n) if G&t==t]
    assert sorted(image)==sorted(tours(r))
    assert len(image)==factorial(r-1)
print("Four forced-path graphs give exactly the required projected monomials")

# The small integer checks here address the interpolation budget.
for n in range(2,25):
    for b,s in combinations(range(1,36),2):
        target=16*n*b*s
        from math import isqrt
        D=isqrt(target)+2*n
        assert (1+D//2)*(1+D//(2*n))>4*b*s
print("Interpolation rectangles: 13685 dimension checks")
