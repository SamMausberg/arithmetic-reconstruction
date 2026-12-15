"""Independent checks for the R23 query, pivot, and lift arguments.

Run with an unoptimized Python 3.10+ interpreter. No external packages.
All numbers in the pivot audit are computed over F_p[t_1,...,t_v].
An exact nonzero Jacobian minor at a regular specialization is a certificate
of a lower bound on transcendence degree. The input is a frozen sample of
parametric families, not all families. No statistical inference is used.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product, permutations
from math import comb, log2, e, log1p
from random import Random

def sizes(n, b):
    return tuple(combinations(range(n), b))

def schedule(limit):
    count = worst = 0
    for N in range(1,limit+1):
        for q in range(1,N+1):
            for s in range(q*q):
                # At a fixed width the most successes occur without failures.
                n, steps = N, 0
                while n>=q:
                    k=min(n-q+1, q*(n+1)//(s+q+1))
                    assert k>=1 and (s+1)*k<=q*(n-k+1)
                    assert s*k//(n-k+1)<q
                    if k<n-q+1:
                        assert 2*(s+q+1)*k>=q*n
                    n-=k
                    steps+=1
                # Convex shrinkage estimate by the non-final steps.
                assert n==q-1
                assert steps<=1+2*(s+q+1)*log1p((N-q)/q)/q+1e-9
                worst=max(worst,steps)
                count+=1
    print(f"corrected deterministic schedule N≤{limit} | {count} budgets | max {worst} successes")

def rank_mod(rows,p):
    piv={}
    for row in rows:
        row=[x%p for x in row]
        for k in range(len(row)):
            c=row[k]
            if not c:
                continue
            if k not in piv:
                scale=pow(c,-1,p)
                piv[k]=[scale*x%p for x in row]
                break
            row=[(x-c*y)%p for x,y in zip(row,piv[k])]
    return len(piv)

def audit_family(U,V,K,p,seed):
    # Matrices are coded by variable labels 1,... or 0 and -1 (unit).
    n,m=len(U),len(K)
    f=n-m
    L={x for X in (U,V) for row in X for x in row if x>0}
    H={x for row in K for x in row if x>0}
    assert L.isdisjoint(H)
    v=len(H|L)
    assert H|L==set(range(1,1+v)) and L==set(range(1,len(L)+1))
    c0=2*m*f-len(L)
    c1=m*m-len(H)
    seen=set()
    marks=set()
    for j,i in product(range(m),repeat=2):
        x=K[j][i]
        if x<=0 or x in seen:
            marks.add((j,i))
        if x>0:
            seen.add(x)
    assert len(marks)==c1
    # A monomial is an exponent vector stored in radix 16; 2m<16.
    assert 2*m<16
    @lru_cache(None)
    def det(rows):
        if not rows:
            return {0:1}
        a=Counter()
        for j,x in enumerate(rows[0]):
            if x==0:
                continue
            add=0 if x==-1 else 1<<(4*(x-1))
            for k,b in det(tuple(r[:j]+r[j+1:] for r in rows[1:])).items():
                a[k+add]+=(-1)**j*b
        return {k:b%p for k,b in a.items() if b%p}
    @lru_cache(None)
    def minor(R,S):
        # det([[K,V_S^t],[U_R,0]])=(-1)^b det(K) det(B_RS).
        return det(tuple(tuple(K[j])+tuple(V[i][j] for i in S) for j in range(m))+
                   tuple(tuple(U[i])+(0,)*len(S) for i in R))
    assert minor((),())
    def echelon(X,R):
        return next(frozenset(J) for J in sizes(m,len(R))
                    if det(tuple(tuple(X[i][j] for j in J) for i in R)))
    def replace(R,i,k):
        return tuple(sorted(set(R)-{k}|{i}))
    def extend(R,i):
        return tuple(sorted(R+(i,)))
    def newjac(x):
        tables=[[1] for _ in x]
        for a,y in zip(tables,x):
            for _ in range(2*m):
                a.append((a[-1]*y)%p)
        @lru_cache(None)
        def value_and_grad(R,S):
            ans=[0]*(v+1)
            for mask,c in minor(R,S).items():
                d=mask
                while d:
                    j=((d&-d).bit_length()-1)//4
                    exp=d>>(4*j)&15
                    c=c*tables[j][exp]%p
                    d-=exp<<(4*j)
                ans[0]+=c
                d=mask
                while d:
                    j=((d&-d).bit_length()-1)//4
                    exp=d>>(4*j)&15
                    # Logarithmic derivative x_j * partial/partial x_j.
                    ans[j+1]+=c*exp
                    d-=exp<<(4*j)
            return tuple(z%p for z in ans)
        return value_and_grad
    rng=Random(seed)
    samples=[newjac([rng.randrange(1,p) for _ in range(v)]) for _ in range(4)]
    counts=Counter()
    for b in range(1,m+1):
        sets=sizes(n,b)
        good={(R,S) for R,S in product(sets,repeat=2) if minor(R,S)}
        assert good
        za={R:echelon(U,R) for R,S in good}
        zd={S:echelon(V,S) for R,S in good}
        widths=[0]*(2*n)
        misses=[0]*(2*n)
        sum_loss=sum_middle=0
        for R,S in good:
            A,D=za[R],zd[S]
            availR=tuple(i for i in range(n) if i not in R)
            availS=tuple(i for i in range(n) if i not in S)
            assert set(R)&set(range(m))<=A and set(S)&set(range(m))<=D
            F={i:sum((replace(R,i,k),S) not in good for k in R) for i in availR}
            G={i:sum((R,replace(S,i,k)) not in good for k in S) for i in availS}
            for z,(T,B,W) in enumerate(((R,A,F),(S,D,G))):
                for j in range(n):
                    if j in T or j in B:
                        widths[n*z+j]+=1
                    else:
                        misses[n*z+j]+=W[j]
            # C_ij is the ratio of bordered determinants, up to sign.
            # Its Jacobian row takes derivative of the numerator and
            # denominator. Remove the uniform nonzero denominator.
            ranks=[]
            for ev in samples:
                q,*dq=ev(R,S)
                if not q or not ev((),())[0]:
                    continue
                rows=[]
                for i,j in product(availR,availS):
                    y,*dy=ev(extend(R,i),extend(S,j))
                    rows.append([(q*t-y*w)%p for t,w in zip(dy,dq)])
                ranks.append((rank_mod(rows,p),rank_mod([x[len(L):] for x in rows],p)))
            assert ranks
            lower=max(r for r,t in ranks)
            cond=max(t for r,t in ranks)
            loss=(c0+c1)-((n-b)**2-f*f-lower)
            middle=c1-((m-b)**2-cond)
            assert loss>=sum(F.values())+sum(G.values())
            assert middle>=sum(F[i] for i in range(m) if i not in A)+sum(G[j] for j in range(m) if j not in D)
            assert middle>=sum(j in D or i in A for j,i in marks), (U,V,K,p,R,S,A,D,marks,ranks,c1,middle)
            sum_loss+=loss
            sum_middle+=middle
            counts["pivots"]+=1
            counts["failed swaps"]+=sum(F.values())+sum(G.values())
            counts["nonempty singular residuals"]+=int(0<f<n-b)
        assert all(n*a+c>=b*len(good) for a,c in zip(widths,misses))
        assert n*sum_middle>=b*c1*len(good)
        assert (n+f)*sum_loss>=b*(c0+c1)*len(good)
        counts["averages"]+=1
    return counts

def sample_pivots():
    rng=Random(237403)
    total=Counter()
    for n,m in ((3,2),(4,2),(4,3),(5,3),(5,4),(6,3)):
        for scenario in range(18):
            nxt=0
            def make_labels(h):
                nonlocal nxt
                if not h:
                    return []
                t=[rng.choice((0,0,-1,1,2,3,4,5,6,7)) for _ in range(h)]
                rename={}
                for j,x in enumerate(t):
                    if x>0:
                        if x not in rename:
                            nxt+=1
                            rename[x]=nxt
                        t[j]=rename[x]
                return t
            extra=iter(make_labels(2*(n-m)*m))
            def make_outer():
                return [[-int(i==j) if i<m else next(extra) for j in range(m)] for i in range(n)]
            U=make_outer()
            V=make_outer()
            vals=iter(make_labels(m*(m-1)//2))
            K=[[next(vals) if j>i else 0 for j in range(m)] for i in range(m)]
            for i in range(m):
                if scenario%3:
                    nxt+=1
                    K[i][i]=nxt
                else:
                    K[i][i]=-1
            rng.shuffle(K)
            perm=list(range(m))
            rng.shuffle(perm)
            K=[[row[j] for j in perm] for row in K]
            for p in (1000003,1000033):
                total.update(audit_family(U,V,K,p,101+scenario))
                total["families"]+=1
    print("singular parameter families |",dict(sorted(total.items())))

def straightening(n=3):
    """Symbolic verification in Z[U,V,E], including arbitrary characteristic.
    Check all squarefree monomials indexed by n x n bit arrays."""
    m=n*n
    ctr=Counter()
    for r in range(n):
        L=m-(n-r)**2
        chains=[]
        for I,J in product(sizes(n,r+1),repeat=2):
            diagonal=frozenset(n*i+j for i,j in zip(I,J))
            alternatives=[]
            for perm in permutations(J):
                if perm!=J:
                    parity=sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])
                    alternatives.append(((-1)**(parity+1), tuple(n*i+j for i,j in zip(I,perm))))
            chains.append((diagonal,alternatives))
        @lru_cache(None)
        def normal(A):
            for diag,others in chains:
                if diag.issubset(A):
                    rest=list(A)
                    for z in diag:
                        rest.remove(z)
                    ans=Counter()
                    for c,perm in others:
                        aa=tuple(sorted(rest+list(perm)))
                        assert sum((z//n+1)*(z%n+1) for z in aa)<sum((z//n+1)*(z%n+1) for z in A)
                        for key,a in normal(aa).items():
                            ans[key]+=c*a
                    return {key:c for key,c in ans.items() if c}
            assert len(set(A))<=L
            return {A:1}
        @lru_cache(None)
        def expand(A):
            # A_ij=sum U_ia V_aj. Ordered tuples encode monomials.
            ans=Counter()
            for indices in product(range(r),repeat=len(A)):
                left=tuple(sorted((z//n,a) for z,a in zip(A,indices)))
                right=tuple(sorted((a,z%n) for z,a in zip(A,indices)))
                ans[left,right]+=1
            return ans
        for mask in range(1<<m):
            A=tuple(i for i in range(m) if mask>>i&1)
            actual=Counter()
            for key,c in normal(A).items():
                for mm,a in expand(key).items():
                    actual[mm]+=a*c
            assert actual==expand(A)
            ctr['identities']+=1
            for bprime in range(mask):
                if bprime.bit_count()==mask.bit_count():
                    assert 2*(mask.bit_count()-(mask&bprime).bit_count())==(mask^bprime).bit_count()>0
                    ctr['equal norm pairs']+=1
        # Every surviving E-subset multiplies one of these identities.
        for s in range((n-r)**2):
            ctr['sparse terms']+=sum(comb(m,t)*2**(m-t) for t in range(s+1))
    assert log2(16*e)/16+log2(128*e)/128+log2(28*e)/14<.9
    print("all bit arrays of order 3 |",dict(sorted(ctr.items())))

if __name__=="__main__":
    schedule(40)
    sample_pivots()
    straightening()
