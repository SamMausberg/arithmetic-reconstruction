"""Finite checks of the normalized price formulas, independent of the basis gadget."""
from itertools import product, combinations_with_replacement

def d(x,y): return (x^y).bit_count()
def price(row,y,b): return row[y]+2*d(y,b)
def envelope(row):
    return tuple(min(price(row,y,b) for y in range(len(row))) for b in range(len(row)))
tests=0
for m in (1,2,3):
    W=range(1<<m)
    for c in product(range(2),repeat=len(W)):
        for a in W:
            assert [y for y in W if price(c,y,a)==c[a]]==[a]
            for b in W:
                good=[y for y in W if (y^a)&(y^b)==0]
                costs=[price(c,y,a)+price(c,y,b) for y in W]
                v=min(c[y] for y in good)
                assert min(costs)==2*d(a,b)+2*v
                assert [y for y in W if costs[y]==min(costs)]==[y for y in good if c[y]==v]
                tests+=1
print(tests,'ordered Boolean endpoint problems, exact optimizer sets')
D=range(4)
functions=set()
for c in product(range(5),repeat=4):
    f=envelope(c)
    minima=[y for y in D if not any(x!=y and price(f,x,y)==f[y] for x in D)]
    assert all(c[x]==f[x] for x in minima)
    assert all(any(all(price(f,x,b)<=price(c,y,b) for b in D) for x in minima) for y in D)
    functions.add(f)
# A map may be optimized independently at each source row for discrete distance.
def error(f,g):
    return max(max(0,max(g[b]-f[b] for b in D)),0)
def gap(f,g):
    return max(0,max(min(max(price(g,x,b)-price(f,y,b) for b in D) for x in D) for y in D))
for f,g in product(sorted(functions),repeat=2):
    assert gap(f,g)==error(f,g)
print(5**4,'integer profiles,',len(functions),'envelopes,',len(functions)**2,'directed errors')
def concat(sizes,weights):
    w=0; bits=0; masks=[]
    for n,t in zip(sizes,weights):
        assert 0<=t<=n
        masks.append(((1<<n)-1)<<bits)
        w|=((1<<t)-1)<<bits
        bits+=n
    return w,masks
rows=0; residues=0
for L,s in product(range(1,6),range(1,5)):
    for r in product(range(L+1),repeat=s):
        m=s*L
        y,F=concat([L]*s,[L-x for x in r])
        assert all(2*(m-y.bit_count())+2*d(y,b)==2*m-2*L+4*x for b,x in zip(F,r))
        rows+=1
        diffs=[(x-r[0])%4 for x in r]
        if any(v%2 for v in diffs): continue
        sizes=[next(n for n in [L+1,L+2] if 2*n%4==v) for v in diffs]
        y,F=concat(sizes,[(2*n+r[0]-x)//4 for x,n in zip(r,sizes)])
        m=sum(sizes)
        assert all(2*(m-y.bit_count())+r[0]+2*d(y,b)==2*m+x for b,x in zip(F,r))
        residues+=1
print(rows,'scaled rows,',residues,'admissible unscaled rows')
# Truth-table verifiers on two input bits and two witness bits, one input at a time.
# Two extra markers keep the known individual optima outside the success set.
n=0
for answers in range(16):
    for x in D:
        a=x<<4; b=a|15
        acc=[a+4+h for h in D if (answers>>h)&1]
        c=[int(y not in acc) for y in range(64)]
        assert [y for y in range(64) if price(c,y,a)+price(c,y,b)==2*d(a,b)]==acc
        n+=1
print(n,'marked witness bijections, including empty fibres')
