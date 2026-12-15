"""Finite checks of the composition, index interval, gap and Fourier calculations."""
from itertools import product, combinations_with_replacement, permutations
from collections import Counter
from functools import lru_cache

def vp(k,p):
    if k==0:return 10000
    n=0
    while k%p==0:
        k//=p
        n+=1
    return n

def pair(M,p):
    m=min(vp(a,p) for a in M)
    return m,vp(M[0]*M[3]-M[1]*M[2],p)-m

ctr=0
for p,a,b,u,v in product((2,3,5),range(3),range(3),range(6),range(6)):
    for w in range(min(u,v)+1):
        X=(p**a,0,0,p**(a+u))
        Y=(p**(b+w),p**(b+v),p**b,0)
        Z=(X[0]*Y[0],X[0]*Y[1],X[3]*Y[2],0)
        assert pair(X,p)==(a,a+u) and pair(Y,p)==(b,b+v)
        assert pair(Z,p)==(a+b+w,a+b+u+v-w)
        ctr+=1
print("Two weights, pairs of matrices:",ctr)

def possibilities(p,t):
    if len(t)==1:yield t;return
    for prefix in possibilities(p,t[:-1]):
        for n in range(t[-1],p*prefix[-1]+t[-1]-t[-2]+1):
            yield prefix+(n,)

ctr=steps=0
for p in (2,3,5):
    for b in range(1,5 if p==2 else 4):
        for tau in combinations_with_replacement(range(1,5),b):
            maximum=sum(t*p**(b-1-i) for i,t in enumerate(tau))
            u=[tau[0]]
            for i in range(1,b):u.append(p*u[-1]+tau[i]-tau[i-1])
            assert sum(u)==maximum
            bysum={}
            for tpl in possibilities(p,tau):
                d=tuple(sorted(tpl))
                assert all(x<=y for x,y in zip(tau,d))
                for i in range(1,b):
                    assert d[i]<=p*d[i-1]+tau[i]-tau[min(i-1,1)]
                assert all(sum(d[i:])<=sum(u[i:]) for i in range(b))
                bysum.setdefault(sum(d),set()).add(d)
                steps+=1
            assert sorted(bysum)==list(range(sum(tau),maximum+1))
            assert bysum[maximum]=={tuple(u)}
            if b==3:
                for S,poss in bysum.items():
                    L=S-tau[0]
                    lo=max(tau[1],-(-(L-tau[2]+tau[1])//(p+1)))
                    hi=min(p*tau[0]+tau[1]-tau[0],L//2,L-tau[2])
                    assert poss=={(tau[0],v,L-v) for v in range(lo,hi+1)}
            ctr+=1
print("Threshold lists:",ctr,"assignments:",steps)
ctr=0
for p in (2,3,5,7,11):
    for b in range(1,6):
        d=[1]
        for j in range(1,b):d.append(p*d[-1]+(p-1)*p**(j-1))
        total=0
        for n in range(p**b):
            if n:total+=p**vp(n,p)
            assert total==sum(n//p**i%p*w for i,w in enumerate(d))
            ctr+=1
print("Fourier entries compared with product valuations:",ctr)

# Recompute the four-variable example directly in the original coordinates.
# Work over F_p[[pi]]. A column of the ideal matrix is a vector of
# polynomials in pi. Eliminate at an entry of least valuation, clearing
# row and column by the integral Schur complement without series division.
def four(p):
    tau=(3,4,3*p+1,3*p+2)
    d=(3,3*p,3*p+2,3*p*p+4*p-2)
    for order in permutations(tau):
        if any(t>w for t,w in zip(order,d)):continue
        for j in range(3):
            assert order[j]>order[3] or p*d[j]-order[j]<d[3]-order[3]
    @lru_cache(None)
    def normal(I):
        if max(I)<p:return [(I,0)]
        j=next(j for j,n in enumerate(I) if n>=p)
        terms=[]
        for k,extra in ([(1,1),(2,2)],[],[(3,2*p-2)],[])[j]:
            J=list(I);J[j]-=p;J[k]+=1
            terms.extend((T,a+extra) for T,a in normal(tuple(J)))
        return terms
    # Filter ranks at each depth by expansion over the residue field.
    pivots={}
    basis=list(product(range(p),repeat=4))
    idx={I:i for i,I in enumerate(basis)}
    columns=[]
    for j in range(4):
        for I in basis:
            J=list(I);J[j]+=1
            row={a*p**4+idx[T]:1 for T,a in normal(tuple(J))}
            if row:columns.append((d[j],row))
    prev=0
    for s in range(1,max(tau)+2):
        pivots={}
        for val,r in columns:
            for power in range(val,s):
                v={i+power*p**4:k for i,k in r.items() if i+power*p**4<s*p**4}
                while v:
                    i=min(v)
                    if i not in pivots:
                        pivots[i]=v;break
                    pivot=pivots[i]
                    fac=v[i]*pow(pivot[i],-1,p)%p
                    for key,c in pivot.items():
                        new=(v.get(key,0)-fac*c)%p
                        if new:v[key]=new
                        else:v.pop(key,None)
        l=s*p**4-len(pivots)
        assert l-prev==p**sum(t>=s for t in tau),(p,s,l-prev)
        prev=l
    print("Four-variable ideal, prime",p,"depths",max(tau)+1)
for p in (2,3,5):four(p)

# Independently locate the minimum valuations of the two diagonal factors
# with a unit change of basis and of their product. Compare permutations.
from itertools import combinations_with_replacement as lists
trials=0
for n in (1,2,3,4):
    for a,b in product(lists(range(4),n),repeat=2):
        lo=a[0]+b[0]
        hi=min(i+j for i,j in zip(a,reversed(b)))
        assert hi==max(min(i+j for i,j in zip(a,d)) for d in permutations(b))
        for v in range(lo,hi+1):
            step=pow(3,v-lo)
            mat=[[3**(a[i]+b[n-1-j])*(int(i==j)+step*int(i==0 and j==n-1 and n>1))
                  for j in range(n)] for i in range(n)]
            assert min(vp(x,3) for row in mat for x in row)==v
            trials+=1
print("First composite weight, sharp endpoints and intermediate cases:",trials)
