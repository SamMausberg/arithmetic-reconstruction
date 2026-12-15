"""Finite consistency checks for How many vectors does a definition need?
Run with Python 3.10+. These tests are independent of the unbounded-width proof.
"""
from itertools import product
from math import gcd

def cost_tables():
    # All tables up to three names and four values, and all monotone Boolean
    # tables on four names. Identify the smallest residual generator support.
    for n,levels in [(0,4),(1,4),(2,4),(3,4),(4,2)]:
        sets=range(1<<n)
        larger=[[u for u in sets if (u&t)==t and u!=t] for t in sets]
        count=0
        for f in product(range(levels),repeat=len(sets)):
            if any(f[t]<f[u] for t in sets for u in larger[t]): continue
            count+=1
            essential=[t for t in sets if f[t]>max([0]+[f[u] for u in larger[t]])]
            masks=[sum(1<<j for j,t in enumerate(essential) if not (t>>i)&1)
                   for i in range(n)]
            for s in sets:
                named=0
                for i,m in enumerate(masks):
                    if (s>>i)&1: named|=m
                got=max([0]+[f[t] for j,t in enumerate(essential) if not (named>>j)&1])
                assert f[s]==got
        print(n,'names,',levels,'levels:',count,'antitone tables, all reconstructed')

def group_check():
    # Coordinates modulo 3, last coordinate modulo 2; l=2.
    pts=list(product(range(3),range(3),range(3),range(2)))
    def mul(g,h):
        a,b,c,j=g
        d,e,f,l=h
        return ((a+(2**j)*d)%3,(b+pow(2,-j,3)*e)%3,
                (c+f+a*pow(2,-j,3)*e)%3,(j+l)%2)
    u,v,t,z=(1,0,0,0),(0,1,0,0),(0,0,0,1),(0,0,1,0)
    assert mul(t,u)==mul(mul(u,u),t)
    assert mul(u,v)==mul(z,mul(v,u))
    for g in pts:
        assert mul(z,g)==mul(g,z)
        assert len({mul(g,h) for h in pts})==len(pts)
        for h in pts:
            for k in pts: assert mul(mul(g,h),k)==mul(g,mul(h,k))
    print('Order 54 quotient: all relations, translations and 157464 associativity tests passed')

def multiply(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y: c[i+j]=(c[i+j]+x*y)%p
    return c

def remainder(a,d,p):
    # d is monic. Reduce in the original polynomial ring.
    a=a[:]
    for i in range(len(a)-len(d),-1,-1):
        f=a[i+len(d)-1]
        if f:
            for j,x in enumerate(d):
                a[i+j]=(a[i+j]-f*x)%p
    return a[:len(d)-1]

def divisibility_check(p,l,r):
    m=1
    for t in r:
        assert gcd(t,m*l*p)==1
        m*=t
    d=[int(i%m==0) for i in range((l-1)*m+1)]
    e=[]
    for t in r:
        stride=l*m//t
        e.append([pow(t,-1,p) if i%stride==0 else 0 for i in range((t-1)*stride+1)])
    atoms=[]
    for x in product(range(2),repeat=len(r)):
        a=[1]
        for bit,poly in zip(x,e):
            term=poly if bit else [(int(i==0)-c)%p for i,c in enumerate(poly)]
            a=remainder(multiply(a,term,p),d,p)
        assert any(a)
        assert remainder(multiply(a,a,p),d,p)==a
        assert all(not any(remainder(multiply(a,b,p),d,p)) for b in atoms)
        atoms.append(a)
    assert [sum(x)%p for x in zip(*atoms)]==[1]+[0]*(len(d)-2)
    # Every Boolean function on up to three bits, evaluated in the quotient.
    for mask in range(1<<len(atoms)):
        nz=any(sum(a[i] for j,a in enumerate(atoms) if (mask>>j)&1)%p
               for i in range(len(d)-1))
        assert nz==bool(mask)
    print(f'F_{p}, l={l}, tags {r}: {len(atoms)} orthogonal idempotents, '
          f'{1<<len(atoms)} Boolean functions, divisibility iff unsatisfiable')

if __name__=='__main__':
    cost_tables()
    group_check()
    divisibility_check(2,3,[5,7])
    divisibility_check(5,2,[3,7,11])
    divisibility_check(3,2,[5,7])


def budget_check():
    # Every Boolean matrix B(x,w) for two existential and two universal bits.
    # For a hit with budget k there can be no strict superset spelling a word.
    k=2
    tags=[sum(1 << (2*i+((x>>i)&1)) for i in range(k)) for x in range(1<<k)]
    options=[s for s in range(1<<(2*k)) if s.bit_count()<=k]
    covers={s:[t for t in range(1<<(2*k)) if t&s==s] for s in options}
    miss=[t for t in range(1<<(2*k)) if any(not(t & (3<<(2*i))) for i in range(k))]
    for B in range(1<<16):
        good=[all((B>>(4*x+w))&1 for w in range(4)) for x in range(4)]
        bad=set(miss+[tag for x,tag in enumerate(tags) if not good[x]])
        zero=[s for s in options if bad.isdisjoint(covers[s])]
        assert set(zero)=={tags[x] for x in range(4) if good[x]}
    print('All 65536 truth tables on two plus two bits: exact sets of successful budgets')

if __name__=='__main__':
    budget_check()
