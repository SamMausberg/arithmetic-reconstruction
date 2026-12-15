"""Small exact tests of the group, theta and incidence equations.
No external packages. Matrices are stored as tuples of rows.
"""
from itertools import product,permutations
from collections import Counter

def groups():
    G=list(permutations(range(3)))
    t=[[G.index(tuple(g[h[i]] for i in range(3))) for h in G] for g in G]
    def match(u,v):
        return all(u[g]*(v[h]-v[t[g][h]])%2==0 for g,h in product(range(6),repeat=2))
    sols=[u for u in product(range(2),repeat=6) if any(u) and match(u,u)]
    assert len(sols)==6
    count=0
    for u,v in product(sols,repeat=2):
        assert match(u,v)==all(a<=b for a,b in zip(u,v))
        count+=int(match(u,v))
    print("S3 over F2: subgroup lines",len(sols),"inclusions",count)

def elliptic():
    # t maps to x+y+x^2 y^2. Parity encodes coefficients.
    delta={(1,0),(0,1),(2,2)}
    polys=set()
    letters=['a','','c','d']
    for i in range(4):
        f={(i,0)}
        for j in range(4):
            c=Counter(''.join(sorted(letters[u]+letters[v])) for u,v in f)
            c[''.join(sorted(letters[i]+letters[j]))]+=1
            terms=tuple(sorted(a for a in c if c[a]%2))
            if terms: polys.add(terms)
            q=Counter((u+x,v+y) for u,v in f for x,y in delta if u+x<4 and v+y<4)
            f={a for a in q if q[a]%2}
    assert polys=={('a','cc'),('ac',),('ad',),('ac','cd'),('cc','d'),('cd',)}
    print("E[2] chart:",', '.join('+'.join(x) for x in sorted(polys)))

def matmul(a,b,p):
    return tuple(tuple(sum(x*y for x,y in zip(r,c))%p for c in zip(*b)) for r in a)

def kron(a,b):
    return tuple(tuple(x*y for x in r for y in s) for r in a for s in b)

def addmat(L,p):
    return tuple(tuple(sum(e)%p for e in zip(*rows)) for rows in zip(*L))

def incidence(p,q,z):
    G=list(product(range(p),repeat=2))
    subs={frozenset(G),frozenset({(0,0)})}
    for x,y in G:
        subs.add(frozenset((x*t%p,y*t%p) for t in range(p)))
    def W(x,y):
        return tuple(tuple(int((i-j-x)%p==0)*pow(z,y*i,q) for j in range(p)) for i in range(p))
    def Winv(x,y):
        return tuple(tuple(int((j-i-x)%p==0)*pow(z,(-y*j)%p,q) for j in range(p)) for i in range(p))
    def T(K):
        return addmat([kron(W(*g),Winv(*g)) for g in K],q)
    def leg(a,r,s):
        I=list(product(range(p),repeat=3))
        return tuple(tuple(a[x[r]*p+x[s]][y[r]*p+y[s]] if x[3-r-s]==y[3-r-s] else 0
                           for y in I) for x in I)
    data={u:T(u) for u in subs}
    for u,t in data.items():
        for x,y in G:
            value=sum(pow(z,(x*b-y*a)%p,q) for a,b in u)%q
            assert value == (len(u)%q if all((x*b-y*a)%p==0 for a,b in u) else 0)
        sym=all(row[i*p+j]==row[j*p+i] for row in t for i,j in G)
        legs=[tuple(tuple(t[a*p+i][b*p+j] for b in range(p)) for a in range(p)) for i,j in G]
        comm=all(matmul(a,b,q)==matmul(b,a,q) for a,b in product(legs,repeat=2))
        assert (sym and comm)==(len(u)==p)
    for u,v in product(subs,repeat=2):
        a,b,c=leg(data[u],0,1),leg(data[v],1,2),leg(data[v],0,2)
        assert (matmul(a,b,q)==matmul(c,a,q))==(v<=u)
    print("Weyl dimension",p,"over F"+str(q)+":",len(subs)**2,"ordered pairs")

def dual():
    # Exhaust all invariant projective tensors for alpha_2^2
    # over D=F2[e]/e^2. x and d act by multiplication and differentiation.
    # A number a+2b represents a+b e.
    def mul(a,b):
        return ((a&1)*b)^((a&2)*(b&1))
    def mm(a,b):
        def dot(r,c):
            v=0
            for x,y in zip(r,c):
                v^=mul(x,y)
            return v
        return tuple(tuple(dot(r,c) for c in zip(*b)) for r in a)
    one=((1,0),(0,1))
    def infinitesimal(x):
        return addmat([kron(x,one),kron(one,x)],2)
    ops=[infinitesimal(x) for x in [((0,1),(0,0)),((0,0),(1,0))]]
    def matrix(u):
        return tuple(tuple(u[i:i+4]) for i in range(0,16,4))
    # The input switch interchanges columns 1 and 2.
    basis=[]
    for a in product(range(2),repeat=12):
        m=matrix(tuple(b for i in range(0,12,3) for b in (a[i],a[i+1],a[i+1],a[i+2])))
        if all(matmul(m,x,2)==matmul(x,m,2) for x in ops):
            basis.append(sum(m,()))
    count=Counter()
    for u,v in product(basis,basis):
        if not any(u): continue
        i=u.index(1)
        if v[i]: continue
        t=matrix([a+2*b for a,b in zip(u,v)])
        legs=[tuple(tuple(t[2*a+r][2*b+s] for b in range(2)) for a in range(2))
              for r,s in product(range(2),repeat=2)]
        if all(mm(x,y)==mm(y,x) for x,y in product(legs,repeat=2)):
            count[u]+=1
    assert len(basis)==8 and sorted(count.values())==[2,2,2]
    print("alpha_2^2: F2 points",len(count),"dual-number points",sum(count.values()))

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    groups()
    elliptic()
    incidence(2,3,2)
    incidence(3,7,2)
    dual()
