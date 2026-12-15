"""Independent tests of principal minors and the difficult interpolation case.
Use Python 3.10+, without optimization. No external packages are required.
"""
from collections import Counter,defaultdict
from itertools import permutations,product
from operator import xor
from functools import reduce

def check_principal(n=4):
    """Test POLYNOMIAL invariance over F2, not invariance on bit inputs."""
    size=1<<n
    pres=[]
    cols={}
    for mask in range(size):
        inds=[j for j in range(n) if mask>>j&1]
        cols[mask]=inds
        pres.append([sum(1<<(n*i+j) for i,j in zip(inds,P)) for P in permutations(inds)])
    # For each v, delta polynomial F(y+tv)-F(y) as y_S*t^k.
    trans=[]
    for v in range(size):
        table=[]
        for mask in range(size):
            h=mask&v
            remainder=0
            while h:
                remainder^=1<<((mask^h)+size*h.bit_count())
                h=(h-1)&mask&v
            table.append(remainder)
        trans.append(table)
    def localmap(X):
        # Flatten the list of B_*,j B_j,* into masks.
        return [sum(X[j]<<(n*i) for i in range(n) if X[i]>>j&1) for j in range(n)]
    ctr=Counter()
    for B in range(1<<(n*n)):
        perm=[i for i,mons in enumerate(pres) if sum((B&m)==m for m in mons)%2]
        X=[(B>>(n*j))&(size-1) for j in range(n)]
        reach=[r|1<<j for j,r in enumerate(X)]
        for k in range(n):
            for j in range(n):
                if reach[j]>>k&1:
                    reach[j]|=reach[k]
        Y=[X[j]&sum(1<<i for i in range(n) if reach[i]>>j&1) for j in range(n)]
        full,cut=localmap(X),localmap(Y)
        for v in range(1,size):
            invariant=reduce(xor,(trans[v][i] for i in perm),0)==0
            compressed=reduce(xor,(cut[i] for i in cols[v]),0)==0
            assert invariant==compressed
            if invariant:
                ctr['invariant']+=1
                if reduce(xor,(full[i] for i in cols[v]),0):
                    ctr['require discarding off-block entries']+=1
            ctr['tests']+=1
    print("principal-minor equivalence |",dict(ctr))

def field(degree=12):
    # Find a primitive polynomial by requiring the orbit of z=1 under x
    # to contain all nonzero elements of the polynomial quotient.
    size=1<<degree
    for mod in range(size+1,size*2,2):
        e=[]
        log=[-1]*size
        z=1
        while z and log[z]<0:
            log[z]=len(e)
            e.append(z)
            z*=2
            if z>=size:
                z^=mod
        if len(e)==size-1 and z==1:
            break
    assert len(e)==size-1
    def mul(x,y):
        if not (x and y):
            return 0
        return e[(log[x]+log[y])%(size-1)]
    def div(x,y):
        assert y
        if not x:
            return 0
        return e[(log[x]-log[y])%(size-1)]
    def power(x,j):
        assert j>=0
        if not j:
            return 1
        if not x:
            return 0
        return e[(log[x]*j)%(size-1)]
    def evaluate_roots(x,roots):
        ans=1
        for z in roots:
            ans=mul(ans,x^z)
        return ans
    def rank(rows):
        pivots={}
        for vec in rows:
            vec=list(vec)
            for j in range(len(vec)):
                v=vec[j]
                if v:
                    if j not in pivots:
                        pivots[j]=[div(y,v) for y in vec]
                        break
                    vec=[x^mul(v,y) for x,y in zip(vec,pivots[j])]
        return len(pivots)
    return size,mul,div,power,evaluate_roots,rank

def check_fibres():
    size,mul,div,power,at,rank=field()
    ctr=Counter()
    for l in (3,4,5,7,8,9):
        # Whenever l is a 2-power divide the fibre by z^l + z,
        # a separable polynomial in characteristic two.
        def psi(x):
            return power(x,l) if l%2 else power(x,l)^x
        fibres=defaultdict(list)
        for z in range(size):
            fibres[psi(z)].append(z)
        good=[row for row in fibres.values() if len(row)==l]
        seed=[row[0] for row in good]
        others={row[0]:row[1:] for row in good}
        D=2*l-1
        for h in range(D,2*D):
            m=(h*l*l+D-1)//D
            p=h*l-m
            t,s=divmod(m,l)
            u=p-t*(l-1)
            assert m<=len(seed) and t>=l
            if u<=0:
                ctr['direct interpolations']+=1
                continue
            assert u<s
            v=l-1-u
            assert v>=l-s
            large=[seed[i*(t+1):(i+1)*(t+1)] for i in range(s)]
            small=[seed[s*(t+1)+j*t:s*(t+1)+(j+1)*t] for j in range(l-s)]
            assert sum(map(len,large+small))==m
            # Compute the possible first derivatives directly from the roots,
            # without invoking partial fractions or Cauchy matrix invertibility.
            output=[[0]*(s*v) for _ in range((l-s)*u)]
            for i,A in enumerate(large):
                rootsA=sum((others[a] for a in A),[])
                assert len(rootsA)==p+v
                denom={x:at(x,[y for y in rootsA if y!=x]) for x in rootsA}
                for j,B in enumerate(small):
                    rootsB=sum((others[b] for b in B),[])
                    assert len(rootsB)==p-u
                    variations=[]
                    for a in A:
                        values=[]
                        for k in range(l-2):
                            delta=0
                            for x in others[a]:
                                delta^=div(mul(power(x,k),at(x,rootsB)),denom[x])
                            values.append(delta)
                        variations.append(values)
                    assert rank(variations)==l-2
                    ctr["pair surjections"]+=1
                    c=1+i*(l-s)+j
                    # Every rank-one evaluation chosen here belongs to the
                    # actual variation span, by the preceding exact rank test.
                    for a,b in product(range(v),range(u)):
                        output[j*u+b][i*v+a]=power(c,a+b)
            assert rank(output)==(l-s)*u
            ctr['kernel-to-cokernel surjections']+=1
            if l in (4,8):
                ctr['inseparable monomial avoided']+=1
    print("interpolation over GF(4096) |",dict(ctr))

def check_counts():
    ctr=0
    for l in range(2,161):
        for r in range(14*l,18*l+1):
            d=l*l
            D=2*l-1
            upper=((r+2)*d-2)//D
            lower=l+((r-2*l+2)*d+D-1)//D
            assert lower>=6*d
            for n in (lower,upper):
                for q in (l,(l+d)//2,d):
                    e=d-q
                    # Difference times l to avoid division.
                    gap=l*(e-r*q-l+1)+(n-l)*(2*q-l)
                    assert gap*l<e*(d+1-n)<=0
                    ctr+=1
    print("integer endpoint checks |",ctr)

if __name__=="__main__":
    check_counts()
    check_fibres()
    check_principal()
