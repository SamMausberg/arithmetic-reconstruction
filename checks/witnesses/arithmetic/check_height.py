"""Check the all-rank determinant budget directly from the entire closed module.
Pure Python 3.11+. The computation does not use the chosen Smith basis of Lemma 1.
"""
from check_four import Field
from random import Random

def compute(field,F,d):
    p,n = field.p,len(d)
    s = d[-1]+1
    todo = [{n*e+i:1} for i,e in enumerate(d)]
    basis = {}
    while todo:
        row = todo.pop()
        k = field.reduce(basis,row)
        if k is None: continue
        t = k//n
        todo.append({q+n:v for q,v in basis[k].items() if q+n<n*s})
        out = {}
        for q,a in basis[k].items():
            degree,i = divmod(q,n)
            for j,h,c in F[i]:
                v = t+p*(degree-t)+h
                if v<s: field.inc(out,v*n+j,field.mul[field.frob[a]][c])
        todo.append(out)
    counts = [sum(k in basis for k in range(j*n,(j+1)*n)) for j in range(s)]
    tau = tuple(next(j for j,val in enumerate(counts) if val>i) for i in range(n))
    # In the echelon basis, the order of a linear combination equals the
    # smallest pivot degree with a nonzero multiplier. This gives L directly.
    L = [s]*n
    for k,row in basis.items():
        for q in row:
            deg,j = divmod(q,n)
            L[j] = min(L[j],p*deg-(p-1)*(k//n))
    def belongs(j,t):
        row = {n*t+j:1}
        while row:
            k = min(row)
            if k not in basis: return False
            mul = field.neg[row[k]]
            for l,c in basis[k].items(): field.inc(row,l,field.mul[mul][c])
        return True
    b = [next(t for t in range(e+1) if belongs(j,t)) for j,e in enumerate(d)]
    return tau,b,L

def check(field,F,d):
    p = field.p
    tau,b,L = compute(field,F,d)
    v = []
    e = [0]
    for x in tau:
        v.append(x+e[-1])
        e.append(p*v[-1]-x)
    q = [w-x for w,x in zip(v,d)]
    m = sum(max(0,x-y) for x,y in zip(b,L))
    mu = max(p*x-y for x,y in zip(d,L))
    assert q==sorted(q) and q[0]==0
    assert m<=min(p*q[-1],(p-1)*v[-1])
    assert mu<=max(e[-2],e[-1]-p*q[-1])
    assert m+mu<=e[-1]
    return m,mu,e[-1]

def main():
    rng = Random(16122026)
    for p in (2,3,5):
        k = Field(p)
        tested = positive = 0
        maxm = 0
        for n in range(2,10):
            for _ in range(150):
                d = tuple(sorted(rng.randint(1,17) for i in range(n)))
                F = [[] for _ in d]
                for i in range(n):
                    for j in range(n):
                        cost = max(0,d[j]-p*d[i])+rng.randrange(6)
                        if rng.randrange(3): F[i].append((j,cost,rng.randrange(1,k.q)))
                        if rng.randrange(6)==0: F[i].append((j,cost+1,rng.randrange(1,k.q)))
                m,mu,e = check(k,F,d)
                tested += 1
                positive += int(m>0)
                maxm = max(maxm,m)
        print("all-rank height",p,"cases",tested,"positive determinant budget",positive,
              "largest budget",maxm,flush=True)
    for p,n in [(2,6),(3,4),(5,3)]:
        k = Field(p)
        tau = tuple(range(1,n+1))
        d = [tau[0]]
        for i in range(1,n): d.append(p*d[-1]+tau[i]-tau[i-1])
        F = [[(i,0,1)]+([(i+1,1,1)] if i+1<n else []) for i in range(n)]
        m,mu,e = check(k,F,d)
        assert m==0 and mu==e
        print("equality",p,tau,d,e,flush=True)

if __name__=="__main__":
    main()
