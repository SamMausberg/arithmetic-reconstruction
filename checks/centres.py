"""Check the numerical witnesses by minors and by enumerating height partitions."""
from itertools import combinations, combinations_with_replacement as lists
from functools import lru_cache
from math import gcd

def determinant(rows):
    if not rows:
        return 1
    if len(rows)==1:
        return rows[0][0]
    return sum(x*(-1)**i*determinant([r[:i]+r[i+1:] for r in rows[1:]])
               for i,x in enumerate(rows[0]) if x)

def smith(M,p):
    n=len(M)
    out=[]
    prev=0
    for k in range(1,n+1):
        d=0
        for I in combinations(range(n),k):
            for J in combinations(range(n),k):
                d=gcd(d,determinant([[M[i][j] for j in J] for i in I]))
        assert d>0
        e=0
        while d%p==0:
            e+=1
            d//=p
        out.append(e-prev)
        prev=e
    return tuple(out)

def diag(p,a):
    return [[p**x if i==j else 0 for j in range(len(a))] for i,x in enumerate(a)]

cases=0
for p in [2,3,5]:
    for n in range(1,4):
        for a in lists(range(4),n):
            for b in lists(range(4),n):
                u,v=a.count(0),b.count(0)
                for k in range(max(0,u+v-n),min(u,v)+1):
                    if k==n:
                        assert a==b==(0,)*n
                        continue
                    lo=max(1,a[k]+b[k])
                    hi=min(a[i]+b[n+k-1-i] for i in range(k,n))
                    assert lo<=hi
                    for d in range(lo,hi+1):
                        X=diag(p,a)
                        Y=diag(p,b[:k]+b[k:][::-1])
                        if k<n-1:
                            Y[k][-1]=p**(d-a[k])
                        Z=[[x*p**a[i] for x in row] for i,row in enumerate(Y)]
                        assert smith(X,p)==a and smith(Y,p)==b
                        c=smith(Z,p)
                        assert c.count(0)==k and c[k]==d and sum(c)==sum(a)+sum(b)
                        for i in range(n):
                            for j in range(n):
                                if i+j<n:assert c[i+j]>=a[i]+b[j]
                                if i+j>=n-1:assert c[i+j+1-n]<=a[i]+b[j]
                        cases+=1
print("Joint rank and first positive weight, matrix witnesses checked by minors:",cases)

@lru_cache(None)
def mincost(p,n,t):
    if n==0:return 0
    return min(sum((p**j-1)//(p-1) for j in parts)
               for parts in lists(range(n+1),min(t,n)) if sum(parts)==n)
cases=0
for p in [2,3,5,7]:
    for n in range(1,7):
        for tau in lists(range(1,5),n):
            for t in range(1,n+1):
                minimum=sum(mincost(p,sum(x>j for x in tau),t) for j in range(max(tau)))
                assert minimum==sum(x*p**((n-1-i)//t) for i,x in enumerate(tau))
                assert minimum==sum(sum(y*p**j for j,y in enumerate(reversed(tau[i::t]))) for i in range(t))
                loss=lambda a:(p**max(0,a)-1)//(p-1)
                maximum=sum(x*p**(n-1-i) for i,x in enumerate(tau))-sum(loss(i) for i in range(t))
                v=[tau[0]]
                for i in range(1,n):
                    v.append(p*v[-1]+tau[i]-tau[i-1]-int(i>=n-t+1))
                assert sum(v)==maximum>=minimum
                assert sorted(v)==v and all(x<=y for x,y in zip(tau,v))
                assert 1+sum(y<p*x+e-d for x,y,d,e in zip(v,v[1:],tau,tau[1:]))==t
                cases+=1
print("Prescribed number of equations, balanced lower and sharp upper sums:",cases)
def marked(p,tau,t):
    b=len(tau)
    marks=set(range(t))
    z=[]
    def c(i):return (p-1)*tau[i]+p*z[i]
    def full(i):return i==0 or z[i]==c(i-1)-int(i in marks)
    for i in range(b):
        z.append(0 if i<t else c(i-t))
    expected=sum(x*p**((b-1-i)//t) for i,x in enumerate(tau))
    size=0
    while True:
        assert sum(z)+sum(tau)==expected
        size+=1
        expected+=1
        free=[j for j in range(b) if j not in marks]
        assert all(z[j]>=c(i) for i,j in enumerate(free))
        assert all(z[i]<=z[i+1]<=c(i)-(i+1 in marks) for i in range(b-1))
        assert all(j>i for i,j in enumerate(free))
        for i in range(b-1):
            if z[i+1]==c(i):
                assert i+1 not in marks and free.index(i+1)<=i
        i=next((j for j in reversed(range(b)) if not full(j)),None)
        if i is None:
            i=next((j for j in range(1,b-1) if j in marks and j+1 not in marks),None)
            if i is None:break
            marks.remove(i)
            marks.add(i+1)
        z[i]+=1
    assert expected-1==sum(x*p**(b-1-i) for i,x in enumerate(tau))-sum((p**i-1)//(p-1) for i in range(1,t))
    return size

print('Lists in prescribed-equation intervals checked at every move:',
      sum(marked(p,tau,t) for p in (2,3,5) for b in range(1,6) for tau in lists(range(1,4),b) for t in range(1,b+1)))
