"""Independent small-case checks for the random-star and stress arguments.

Only Python and NumPy are needed. A nonzero modular minor certifies a
nonzero polynomial in characteristic zero. A zero at one specialization
is inconclusive. The printed finite-n counts do not test a limiting law.
"""
from itertools import combinations
from math import comb, isqrt
from random import Random
import numpy as np

P = 1000003
rng = Random(211223)
def F(n, t):
    return n*t - t*(t+1)//2
def T(q):
    return q*(q+1)//2

def arithmetic():
    checked = 0
    for q in range(1, 257):
        for t in range(2, 2*q+2):
            # For t >= 2q the costs at fixed u are nondecreasing in t.
            local = [(q-u)*(t-u)+T(u) for u in range(min(t//2,q)+1)]
            global_ = [(q-u)*(t-u)+T(u-1) for u in range(1,min((t+1)//2,q)+1)]
            if t >= 2*q:
                assert min(local) == T(q)
                for u, cost in enumerate(global_, 1):
                    b = q-u
                    assert 2*cost == q*(q-1)+2*b*(t-2*q)+3*b*b+b
                    if b*b >= 4*q:
                        assert cost > T(q)-1
            else:
                ell = t//2
                assert 8*min(local) >= 4*q*t-t*t
                assert min(global_) == global_[-1] == q*ell-T(ell)
                assert 8*min(global_) >= 4*q*t-t*t-4*q
                assert 6*min(global_) >= q*t
            checked += 1
    for n in range(3, 300):
        for q in range(1,(n-1)//2+1):
            for t in [1, q, 2*q]:
                # Multiply the displayed margin by 8n^2.
                lhs = n*n*(4*q*t-t*t)-4*q*q*(2*n*t-t*t)
                rhs = t*(n-2*q)*(4*q*n-(n+2*q)*t)
                assert lhs == rhs and lhs >= 2*q*t*(n-2*q)**2
    # The cut bound with D=ceil(k/2) is strict for all q>256 when
    # min{1,D/(2 Delta)}=1. The other case is >= 4qk.
    for q in range(257, 10001):
        for k in [1,2,isqrt(4*q)]:
            assert q*q > 8*q*k
            assert q*q*((k+1)//2) > 16*q*k*(q//64)
    print("codimension/margin checks",checked,"(q,t) pairs and cut checks to q=10000")

def rank_histogram(n,d):
    # Evaluate the primal rigidity matrix at an independent specialization.
    x = [[rng.randrange(P) for _ in range(d)] for i in range(n)]
    edges = list(combinations(range(n),2))
    rows = []
    for i,j in edges:
        v = [0]*(n*d)
        for a in range(d):
            v[d*i+a] = (x[i][a]-x[j][a])%P
            v[d*j+a] = -v[d*i+a]%P
        rows.append(v)
    N = len(rows)
    basis, hist = {}, [[0]*(N+1) for _ in range(N+1)]
    def visit(j,k):
        if j==N:
            hist[k][len(basis)]+=1
            return
        visit(j+1,k)
        v = rows[j][:]
        for p in range(n*d):
            if not v[p]: continue
            if p not in basis:
                inv = pow(v[p],-1,P)
                basis[p] = [a*inv%P for a in v]
                visit(j+1,k+1)
                del basis[p]
                return
            c,row = v[p],basis[p]
            for i in range(p,len(v)):
                v[i] = (v[i]-c*row[i])%P
        visit(j+1,k+1)
    visit(0,0)
    assert all(sum(hist[k])==comb(N,k) for k in range(N+1))
    assert hist[N][F(n,d)]==1
    return hist

def stars():
    count=0
    for n in range(3,7):
        N=comb(n,2)
        for d in range(1,n):
            hist=rank_histogram(n,d)
            count+=2**N
            for a,b in [(0,1),(1,8),(1,3),(1,2),(4,5),(1,1)]:
                # u=a/b, p=A/b^2. Keep the entire comparison integral.
                A=b*b-(b-a)**2
                gap, nullity, fail, dep = 0,0,0,0
                for k,ranks in enumerate(hist):
                    weight=A**k*(b*b-A)**(N-k)
                    for r,m in enumerate(ranks):
                        gap+=m*weight*(F(n,d)-r)
                        nullity+=m*weight*(k-r)
                        fail+=m*weight*(r<F(n,d))
                        dep+=m*weight*(r<k)
                gap2,null2=0,0
                for x in range(n+1):
                    weight=comb(n,x)*a**x*(b-a)**(n-x)*b**(2*N-n)
                    gap2+=weight*(F(n,d)-F(n,min(x,d)))
                    null2+=weight*(F(n,x)-F(n,min(x,d)))
                assert fail<=gap<=gap2 and dep<=nullity<=null2
                assert gap2-gap==null2-nullity
    print("primal finite-field ranks on",count,"labelled graph/dimension pairs, 6 exact rational probabilities")

def reduce_mod(M):
    a = M.copy()%P
    nr,nc=a.shape
    pivots=[]
    for j in range(nc):
        i=len(pivots)
        nz=np.flatnonzero(a[i:,j])
        if not len(nz): continue
        r=i+nz[0]
        a[[i,r]]=a[[r,i]]
        a[i,j:]=a[i,j:]*pow(int(a[i,j]),-1,P)%P
        a[i+1:,j:]=(a[i+1:,j:]-a[i+1:,j,None]*a[i,j:])%P
        pivots.append(j)
        if len(pivots)==nr: break
    if len(pivots)!=nc-1:
        return len(pivots), None
    v=np.ones(nc,dtype=np.int64)
    for i,j in reversed(list(enumerate(pivots))):
        v[j]=(-a[i,j+1:]@v[j+1:])%P
    assert not np.any((M@v)%P)
    return len(pivots), v

def stress(A,H,verify=False):
    """H contains the local missing edges, dropping its last edge for global."""
    q,n=A.shape
    assert len(H)==T(q)
    i,j=np.triu_indices(q)
    r,s=np.array(H).T
    M=(A[i[:,None],r]*A[j[:,None],s]+(i!=j)[:,None]*A[j[:,None],r]*A[i[:,None],s]).T%P
    rank,v=reduce_mod(M[:-1])
    if v is None:
        return False,0
    local = bool(M[-1]@v%P)
    Z=np.zeros((q,q),dtype=np.int64)
    Z[i,j]=v
    Z[j,i]=v
    k=reduce_mod(Z)[0]
    if verify:
        S=(A.T@Z%P)@A%P
        assert not np.any(S[r[:-1],s[:-1]])
        assert reduce_mod(S)[0]==k
    return local,k

def orders():
    # Hand-built obstruction for q=2. The two global missing edges form
    # a 2-star, so its centre belongs to ker Z for all generic A.
    A = np.array([[1,0,1,3,4,6],[0,1,2,4,2,3]],dtype=np.int64)
    assert stress(A,[(0,1),(0,2),(1,2)],True)==(True,1)
    assert stress(A,[(0,1),(2,3),(4,5)],True)==(True,2)
    print("q=2 control, 2-star vs matching, local basis in both, stress ranks 1 and 2")
    for n,Q,trials in [(16,6,60),(32,13,30),(48,20,12)]:
        E=list(combinations(range(n),2))
        cnt=local=glob=singular=0
        for rep in range(trials):
            rng.shuffle(E)
            for q in range(1,Q+1):
                A=np.array([[rng.randrange(P) for i in range(n)] for j in range(q)],dtype=np.int64)
                ok,k=stress(A,E[:T(q)],True)
                cnt+=1
                local+=ok
                glob+=k==q
                singular+=ok and k<q
        print("sample",n,"vertices",cnt,"order/dimension pairs",local,"local certificates",glob,"global certificates",singular,"local but k<q at test point")
if __name__=="__main__":
    arithmetic()
    stars()
    orders()
