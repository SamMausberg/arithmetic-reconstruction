"""Rank-two gates, counts, and the exceptional set for a systematic linear map.
These are finite algebraic checks. No computational assumption is tested.
"""
from itertools import product
from collections import Counter

F=range(3)
vectors=list(product(F,repeat=2))
def dot(r,c):
    return sum(x*y for x,y in zip(r,c))%3

def unique(choices,*conditions):
    u=[r for r in choices if all(dot(r,c)==a for c,a in conditions)]
    if len(u)!=1: raise AssertionError((u,conditions))
    return u[0]

def column(a): return (a,1)
v=list(map(column,F))
w=[(1,a) for a in F]

def operation(a,b,division=False):
    # All new values are determined by observed products. Do not use a
    # closed form for the result when constructing the auxiliary vectors.
    l=unique(w,(column(a),0))
    p=unique(w,(l,0))
    q=unique(v,(p,0))
    h=unique([(x,0) for x in F],(q,1))
    r=unique(vectors,(h,1),(column(b),0))
    if division:
        j=unique([(0,x) for x in F],(r,1))
        k=unique(w,(j,1))
        return unique(v,(k,0))[0]
    return unique(v,(r,1))[0]

def addterm(a,b): return operation(operation(a,0),b)
def multiply(a,b): return operation(operation(a,1,True),b,True)

for a,b in product(F,repeat=2):
    if a: assert operation(a,b)==(b-a)%3
    if a and b:
        assert multiply(a,b)==a*b%3
        assert b == (-operation(a,b,True)*a)%3
    for c,d in product(F,repeat=2):
        if not (c*d*(a+c)*(b+d))%3:continue
        x,y=addterm(c,a),addterm(d,b)
        z=multiply(x,y)
        z=operation(multiply(x,d),z)
        z=operation(multiply(c,y),z)
        assert addterm(multiply(c,d),z)==(a*b)%3
        assert operation(c,addterm(x,b))==(a+b)%3
print("Ternary gates: every valid choice of shifts gives the required sum and product")

for q in [2,3,5,7]:
    points=[]
    for x,y,u,vv in product(range(q),repeat=4):
        if all(a%q==0 for a in [x*u,y*vv,x+vv-1,y+u-1]):
            assert (1-2*u)**2%q==1
            points.append((x,y,u,vv))
    assert sorted(points)==[(0,0,1,1),(1,1,0,0)]
print("Four-product choice: two simple branches in each of four characteristics")

def mv(t,d,n):
    return sum(((d & (t >> i)).bit_count()%2)<<i for i in range(3*n))
# Reversing the order of input bits converts the short windows above to
# Toeplitz rows. For every d != 0 their outputs must be equiprobable.
for n in [1,2,3]:
    tapes=range(1<<(4*n-1))
    for d in range(1,1<<n):
        cnt=Counter(mv(t,d,n) for t in tapes)
        assert len(cnt)==1<<(3*n)
        assert set(cnt.values())=={1<<(n-1)}
    # A fixed example of a seed map, including possible coincidences.
    g=[(s*s*17+3*s+1)%(1<<(4*n)) for s in range(1<<n)]
    bad=0
    for t in tapes:
        groups={}
        for b,s in product(range(1<<n),repeat=2):
            y=g[s]^b^(mv(t,b,n)<<n)
            groups.setdefault(y,set()).add(b)
        conflict=any(len(B)>1 for B in groups.values())
        by_pairs=any((dd:=(a^b)%(1<<n))!=0 and mv(t,dd,n)==((a^b)>>n)
                     for a,b in product(g,repeat=2))
        assert conflict==by_pairs
        assert len(groups)<=1<<(2*n)
        bad+=conflict
    assert bad*(1<<n)<=len(tapes)
    print("Toeplitz length",n,"bad choices",bad,"of",len(tapes))
