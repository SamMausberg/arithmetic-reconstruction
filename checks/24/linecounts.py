"""Exhaust the normalized Fano lifts with small binary residue rings."""
from itertools import product
from collections import Counter


def check(depth,mixed):
    modulus=2**depth
    def valuation(x):
        return depth if not x else (x&-x).bit_length()-1
    def add(a,b):
        return (a+b)%modulus if mixed else a^b
    def mul(a,b):
        if mixed: return a*b%modulus
        out=0
        while b:
            if b&1:out^=a
            a,b=a<<1,b>>1
        return out%modulus
    def diff(a,b):return (a-b)%modulus if mixed else a^b
    def det(raw):
        u1,u2,u3,v1,v2,v3=raw
        a,b,c=1+u1,1+u2,1+u3
        return add(diff(diff(mul(v2,c),b),diff(mul(a,c),v1)),
                   mul(v3,diff(mul(a,b),mul(v1,v2))))
    counts=Counter(tuple(map(valuation,data))+(valuation(det(data)),)
                   for data in product(range(0,modulus,2),repeat=6))
    for colors in product(range(1,depth+1),repeat=7):
        t=min(colors)
        c=colors.count(t)
        e=1 if mixed else depth
        if t==depth: n=int(e>=depth)
        elif e<t or c%2!=int(t==e): n=0
        else: n=2**(t+1-depth+sum(depth-x-1 for x in colors if x<depth))
        assert n==counts[colors],(colors,n,counts[colors])
    print(f'depth={depth} mixed={mixed} normalized lifts={sum(counts.values())} labelled lists={len(counts)}')


for depth in range(1,5):
    for mixed in (True,False):
        check(depth,mixed)
