"""Finite checks for 4.4, 4.5 and 7.5–8. Standard library only."""
from itertools import product, combinations_with_replacement
from collections import Counter
from math import prod


def length(C):
    k=len(C).bit_length()-1
    assert len(C)==2**k
    return k


def test_observations():
    # Enumerate the images of every 2 by 2 matrix over Z/8.
    modules=set()
    for a,b,c,d in product(range(8),repeat=4):
        modules.add(frozenset(((a*x+b*y)%8,(c*x+d*y)%8)
                              for x,y in product(range(8),repeat=2)))
    s=3
    cases=0
    for C in modules:
        kernels={(a,b):{(x,y) for x,y in C if x%2**a==y%2**b==0}
                 for a,b in product(range(s+1),repeat=2)}
        for (a,b),K in kernels.items():
            cases+=1
            assert length(K)==min(length(kernels[i*s,j*s])+i*(s-a)+j*(s-b)
                                  for i,j in product(range(2),repeat=2))
            for j in range(s):
                t=2**(s-j-1)
                multiple={(t*x%8,t*y%8)for x,y in K}
                socle={(x,y)for x,y in multiple if x%4==y%4==0}
                assert length(socle)==length(kernels[max(a,j),max(b,j)])-length(
                    kernels[max(a,j+1),max(b,j+1)])
            for (i,j),L in kernels.items():
                assert (K<=L)==(length(K)==length(kernels[max(a,i),max(b,j)]))
    print('Z/8 plane:',len(modules),'images,',cases,'choices of image and precisions')


def add(x,y,q):
    # Powers in the monomial basis 1,t,...,t^{q-1}, where t^q=t.
    if x+y==0:return 0
    return 1+(x+y-1)%(q-1)


def weights(p,d):
    return [sum(v*i for v,i in zip(d,reversed(digits)))
            for digits in product(range(p),repeat=len(d))]


def close_order(v,q):
    # Min-plus multiplication of basis powers, adjoining their products.
    changed=True
    while changed:
        changed=False
        for x,y in combinations_with_replacement(range(1,q),2):
            z=add(x,y,q)
            if v[x]+v[y]<v[z]:
                v[z]=v[x]+v[y]
                changed=True
    return v


def graded_layers(p,d):
    # Initial multiplication table of the scaled power basis.
    q=p**len(d)
    v=weights(p,d)
    assert close_order(v.copy(),q)==v
    def mul(x,y):
        z=add(x,y,q)
        return z if v[z]==v[x]+v[y] else None
    positive=set(range(1,q))
    layers=[]
    while positive:
        decomposed={mul(x,y) for x,y in combinations_with_replacement(positive,2)}
        layers.append(sorted(v[x] for x in positive-decomposed))
        positive={add(0,(p*x-1)%(q-1)+1,q) for x in positive
                  if v[(p*x-1)%(q-1)+1]==p*v[x]}
    assert sorted(sum(layers,[]))==sorted(d)
    # The kernel ideal on all nonzero components has exponent min(d).
    special=[]
    for step in range(min(d)+1):
        special.append(v.count(0))
        v=close_order([max(0,x-1)for x in v],q)
    assert special==[1]*min(d)+[q]
    return layers


def test_orders():
    n=0
    for p,b in [(2,4),(3,3),(5,2)]:
        for d in product(range(1,6),repeat=b):
            if all(y<=p*x for x,y in zip(d,d[1:]+d[:1])):
                graded_layers(p,d)
                n+=1
        for d in combinations_with_replacement(range(1,6),b):
            if all(y<=p*x for x,y in zip(d,d[1:])):
                assert min(d)*b<=sum(d)<=min(d)*(p**b-1)//(p-1)
            # Independent cyclic factors. Tuple labels give the kernel
            # exponent by the smallest d with a nonzero label.
            e=[min([t for t,z in zip(d,x) if z] or [99])
               for x in product(range(p),repeat=b)]
            for j in range(7):
                special_rank=prod(p if t<=j else 1 for t in d)
                assert sum(t>j for t in e)*special_rank==p**b
    print('Cyclic assignments checked:',n)
    for d in [(1,2,3),(1,3,2)]:
        print('F27',d,'graded cotangent degrees by layer',graded_layers(3,d))
    assert Counter(weights(3,(1,2,3)))==Counter(weights(3,(1,3,2)))


test_observations()
test_orders()
