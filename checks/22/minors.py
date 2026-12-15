"""Finite checks of the lists of minors. No algebraic genericity assumption is tested."""
from itertools import permutations
from collections import Counter

def packing(n,d):
    shift=2*n*d
    row=[(t//d+t%d)%n if t<shift else (t-shift)%n for t in range(n*n)]
    assert Counter(row)=={i:n for i in range(n)}
    z=[None]*(n*n)
    byrow=[[] for i in range(n)]
    for t,i in enumerate(row):byrow[i].append(t)
    for ts in byrow:
        assert sum(t%d==d-1 for t in ts)>=2
        for u,t in enumerate(sorted(ts,key=lambda t:(t%d,t))):z[t]=u
    edges=[]
    for t in range(0,n*n-d+1,d):
        cols=[]
        for a in range(d):
            assert row[t+a]==(row[t]+a)%n
            if a:assert z[t+a]>=z[t+a-1]+2
            col=(z[t+a]-row[t+a])%n
            cols.append(col);edges.append((row[t+a],col))
        assert len(set(cols))==d
        # Every cross sum is already reduced, including at a wrap.
        assert 0<=z[t] and z[t+d-1]<n
        if n<=10:
            w=lambda p:sum(((row[t+a]+cols[p[a]])%n)**2 for a in range(d))
            assert w(range(d))==max(map(w,permutations(range(d))))
    assert len(set(edges))==n*n//d*d
    return len(edges)//d

def windows(n,k,f):
    used=set()
    cases=0
    for e in range(1 if f else 2):
        for l in range(n if not e else 1):
            I=[(l+a)%n for a in range(k)]
            J=[(e-l+a)%n for a in range(k)]
            if I[:f]!=sorted(I[:f]) or J[:f]!=sorted(J[:f]):continue
            M=[(I[a],n+a) for a in range(f)]+[(n+a,J[a]) for a in range(f)]
            M+=[(I[a],J[a]) for a in range(f,k)]
            assert not used.intersection(M)
            used.update(M)
            if n<=9:
                rows=I+list(range(n,n+f)); cols=J+list(range(n,n+f))
                def score(T):
                    return (sum(((i+j)%n)**2 for i,j in T if i<n and j<n),
                            tuple(sorted(((-i,-j)for i,j in T if j>=n),reverse=True)),
                            tuple(sorted(((-j,-i)for i,j in T if i>=n),reverse=True)))
                def candidates():
                    for p in permutations(cols):
                        if any(x>=n for x in p[k:]):continue
                        yield list(zip(rows,p))
                assert score(M)==max(map(score,candidates()))
            cases+=1
    assert cases>n-f*f
    return cases

print("Disjoint diagonal terms:",sum(packing(n,d)for n in range(2,73)for d in range(1,n//2+1)))
print("Disjoint bordered terms:",sum(windows(n,k,f)for n in range(3,38)for k in range(1,(n-1)//2+1)for f in range(k+1)))
