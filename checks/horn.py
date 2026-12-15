"""Horn test for padded lists in Theorem 8.1. All inputs in increasing order.

python3 checks/horn.py 0,1,4 0,1,4 3,3,4
python3 checks/horn.py 0,1,4 0,1,4 2,3,5
Use '' for an empty list. No arguments runs the finite checks.
The index triples in a failure use decreasing order, with indices starting at 1.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
import sys

def selected(a,I):
    return sum(a[i-1] for i in I)

@lru_cache(None)
def tests(n,r):
    # Fulton, (8)-(9), with 1-based indices.
    choices=list(combinations(range(1,n+1),r))
    pools={}
    for K in choices:
        pools.setdefault(sum(K),[]).append(K)
    terms=[]
    for I,J in product(choices,repeat=2):
        s=sum(I)+sum(J)-r*(r+1)//2
        for K in pools.get(s,()):
            if all(selected(I,F)+selected(J,G)<=selected(K,H)+p*(p+1)//2
                   for p in range(1,r) for F,G,H in tests(r,p)):
                terms.append((I,J,K))
    return tuple(terms)

def violation(a,b,c):
    n=len(a)
    if not all(len(x)==n and list(x)==sorted(x) and all(isinstance(t,int) and t>=0 for t in x)
               for x in (a,b,c)):
        raise ValueError("Use increasing nonnegative integer lists of the same padded length.")
    if sum(c)!=sum(a)+sum(b):
        return "Total differs: %d != %d + %d"%(sum(c),sum(a),sum(b))
    x,y,z=a[::-1],b[::-1],c[::-1]
    for r in range(1,n):
        for I,J,K in tests(n,r):
            left=selected(z,K)
            right=selected(x,I)+selected(y,J)
            if left>right:
                return "Horn inequality fails in decreasing order at I=%s, J=%s, K=%s: %d > %d"%(I,J,K,left,right)
    return None

def check():
    assert violation((),(),()) is None
    assert violation((0,1,4),(0,1,4),(3,3,4))
    assert violation((0,1,4),(0,1,4),(2,3,5)) is None
    count=0
    for n in range(1,6):
        for a,b in product(combinations_with_replacement(range(3),n),repeat=2):
            for p in set(permutations(b)):
                c=tuple(sorted(x+y for x,y in zip(a,p)))
                assert violation(a,b,c) is None
                count+=1
    print('Diagonal triples through length five:',count)
    count=0
    for n in (2,3):
        for a,b in product(combinations_with_replacement(range(4),n),repeat=2):
            for c in combinations_with_replacement(range(a[-1]+b[-1]+1),n):
                if sum(c)!=sum(a)+sum(b):continue
                ok=all((i+j>=n or c[i+j]>=a[i]+b[j]) and
                       (i+j<n-1 or c[i+j+1-n]<=a[i]+b[j])
                       for i in range(n) for j in range(n))
                assert ok==(violation(a,b,c) is None)
                count+=1
    print('Triples compared with the two Weyl families in lengths two and three:',count)
    print(violation((0,1,4),(0,1,4),(3,3,4)))

if __name__=='__main__':
    if len(sys.argv)==1:
        check()
    elif len(sys.argv)==4:
        try:
            data=[tuple(map(int,t.split(','))) if t else () for t in sys.argv[1:]]
            issue=violation(*data)
        except ValueError as e:
            sys.exit(str(e))
        print(issue or 'Realizable with the base allowed to vary.')
        sys.exit(int(issue is not None))
    else:
        sys.exit(__doc__)
