"""ED §7. Enumerate signed jumps and all their threshold tests on small domains."""
from itertools import accumulate
from functools import lru_cache
from math import ceil,log2

def profiles(n, signed):
    def walk(h,b):
        if 3*h-5>n:
            yield ()
            return
        for m in range(-(b//(3*h-5)) if signed else 0,b//(3*h-1)+1):
            for rest in walk(h+1,b-abs(m)*(3*h-(5 if m<0 else 1))):
                yield (m,)+rest
    return [tuple(accumulate(w)) for w in walk(2,n)]

def solve(n,signed):
    rows=profiles(n,signed)
    full=(1<<len(rows))-1
    probes={full}
    for column in zip(*rows):
        masks={sum((x<=t)<<i for i,x in enumerate(column)) for t in set(column)}
        probes={x&y for x in probes for y in masks}
    probes.discard(0)
    probes.discard(full)
    # Every multi-coordinate threshold is an intersection of these masks.
    fixed=0
    adjacent=[]
    for sign in [1,-1] if signed else [1]:
        cost=5 if sign==1 else 1
        for t in range(n//cost):
            w=[0]*len(rows[0])
            w[0]=sign*t
            chain=[rows.index(tuple(accumulate(w)))]
            for i in reversed(range(len(w))):
                if 3*(i+2)-(1 if sign>0 else 5)+t*cost>n: continue
                u=w.copy()
                u[i]+=sign
                chain.append(rows.index(tuple(accumulate(u))))
            adjacent.extend(zip(chain,chain[1:]))
            fixed+=len(chain)-1
    assert all(sum(((z>>i)^(z>>j))&1 for i,j in adjacent)<=1 for z in probes)
    # Build the claimed optimal fixed list independently and separate all pairs.
    qs=[(i,t) for i in range(len(rows[0])) for t in range(-n,n+1)
        if (t>=0 and 3*i+5+5*t<=n) or (signed and t<0 and 3*i-t<=n)]
    assert len(qs)==fixed
    assert len({tuple(w[i]<=t for i,t in qs) for w in rows})==len(rows)
    @lru_cache(None)
    def depth(S):
        if not S&(S-1): return 0
        bound=ceil(log2(S.bit_count()))
        best=S.bit_count()
        splits={min(S&q,S&~q) for q in probes}-{0}
        for a in sorted(splits,key=lambda x:abs(x.bit_count()-(S^x).bit_count())):
            if max(a.bit_count(),(S^a).bit_count())>1<<(best-2): continue
            best=min(best,1+max(depth(a),depth(S^a)))
            if best==bound: break
        return best
    d=depth(full)
    if signed:assert d>=max(0,(n+3)//6-1)
    print(n, int(signed),len(rows),len(probes),fixed,d)

print('n signed profiles nonconstant_tests min_fixed min_adaptive')
for n in range(5,12): solve(n,True)
for n in range(5,24): solve(n,False)
