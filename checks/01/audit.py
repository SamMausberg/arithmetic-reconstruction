"""Check the exact cutoff formulas against necessary scalar tests and explicit obstructions."""
from math import lcm
from itertools import product
from exhaust import shape,period,formula

def candidates(q,d,D):
    L=period(d)
    for a in range(L):
        yield (a,0)
        for i in range(1,d):
            if all((i-pow(q,a,q**f-1))%(q**f-1)==0 for f in range(1,min(d,D//(i+1))+1)):
                yield (a,i)

def possible(q,d,D):
    for a,i in candidates(q,d,D):
        yield a,i

def mul(a,b):
    c=0
    for _ in range(5):
        if b&1:
            c ^= a
        b >>= 1
        a <<= 1
        if a&32:
            a ^= 0b100101
    return c

def frob(a,n):
    for _ in range(n):
        a=mul(a,a)
    return a

def explicit():
    assert len({frob(2,j) for j in range(5)})==5
    assert all(frob(c,5)==c for c in range(32))
    print("At dimension 25, F32 = F2[z]/(z^5+z^2+1)")
    print("z^4 and z^16 as bit vectors:",f"{frob(2,2):05b}",f"{frob(2,14):05b}")
    assert frob(2,2)!=frob(2,14)
    assert sum(frob(c,2)!=frob(c,14) for c in range(32))==30
    print("30/32 scalars witness the failed product.")
    def times(x,y):
        a,b,c=x
        d,e,f=y
        return (a*d,(a*e+b*f)%2,c*f)
    elements=list(product(range(2),repeat=3))
    idem=[x for x in elements if times(x,x)==x]
    span={tuple(sum(z)%2 for z in zip(x,y)) for x in idem for y in idem}
    assert set(elements)==span
    print("Idempotents span the binary triangular algebra.")
    assert all((u==1 and v==0)==(v==0 and (u+v)%p==1)
               for p in [2,3,5,7] for u,v in product(range(p),repeat=2))
    print("Mixed-characteristic evaluations at 0 and p force the two coefficients.")

def table():
    cases=0
    for q in (2,3,4,5,7,8,9,11,16):
        for d in range(2,9):
            h,s,Q=shape(q,d)
            T=(s+1)*Q
            H=max(d*h,2*s+1)
            L=period(d)
            assert T>=H and 2*Q>=d+2
            for D in sorted(set([H,T-1,T]+([*range(H,T+1)] if q==2 and d==5 else []))):
                if D<H:
                    continue
                pairs=list(possible(q,d,D))
                assert len(pairs)==formula(q,d,D)
                assert all(i==0 or i in [q**j for j in range(h)] for a,i in pairs)
                assert (len(pairs)==L+h)==(D>=T)
                cases+=1
                if q==2 and d==5:
                    print(f"q=2 d=5 D={D} possible profiles={len(pairs)}")
    print(cases,"scalar-test comparisons with the count formula")
    for q in (2,3,4,5,7,8,9,11,16,49,121):
        for d in range(2,151):
            h,s,Q=shape(q,d)
            assert max(d*h,2*s+1)<=(s+1)*Q and d+2<=2*Q
            for j in [0,h-1]:
                r=q**j
                b=j+period(Q-1)
                assert (b-j)%Q
                assert all((b-j)%f==0 for f in range(1,Q))
                assert (Q*(r+1)-1)//(r+1)==Q-1
    print("1,639 parameter pairs pass the numerical bounds and both lower-bound exponent checks.")

if __name__=='__main__':
    explicit()
    table()
