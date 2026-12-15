"""Independent small calculations for RC and SP. No floating-point comparisons."""
from itertools import product
from math import comb, gcd

def bc(s,j):
    return comb(s,j) if s>=0 else (-1)**j*comb(j-s-1,j)

def differences(values,p):
    # Coefficients of the expansion in binomial polynomials, in order.
    a=[]
    while values:
        a.append(values[0]%p)
        values=[(b-a)%p for a,b in zip(values,values[1:])]
    return a

def check_join():
    count=0
    for p in (2,3,5,7,11):
        for l in (2,3,4,5,7,12):
            if gcd(p,l)>1: continue
            inv=pow(p,-1,l)
            a=[inv*i%l-l*(i%2) for i in range(p)]
            for d in range(9):
                c=[0]*(p*d+1)
                c[-1]=1
                for h in range(1,d+1):
                    for i,v in enumerate(differences([bc(j,h) for j in a],p)):
                        c[p*(d-h)+i]+=v
                for z in range(-80,81):
                    V,u=divmod(z,p)
                    assert (p*(V+a[u])-z)%l==0
                    assert (bc(V+a[u],d)-sum(t*bc(z,i) for i,t in enumerate(c)))%p==0
                    count+=1
    print("Signed carry expansions",count)

def check_cycle():
    edges=[(1,1),(1,3),(2,3),(2,2),(3,2),(3,1)]
    table={e:(-1)**i for i,e in enumerate(edges)}
    for u,v in product(range(4),repeat=2):
        assert table.get((u,v),0)%2==(u&v).bit_count()%2
    for u in range(4):
        assert sum(table.get((u,v),0) for v in range(4))==0
        assert sum(table.get((v,u),0) for v in range(4))==0
    for p in (3,5,7,11):
        def odd(z):return z//p+(z%p)%2
        for z in range(400):
            assert odd(z)==-odd(-z) and (odd(z)-z)%2==0
    print("Walsh lift, row and column balance, signed division passed")

def check_indicators():
    count=0
    for p,k in [(2,4),(3,4),(5,2)]:
        for bits in product(range(2),repeat=k*k):
            first=[sum(bits[i:i+k]) for i in range(0,len(bits),k)]
            second=sum(v//p for v in first)
            R0=sum(v%p for v in first)
            R1=second%p
            root=second//p
            assert sum(bits)==p*p*root+p*R1+R0
            P=p*p
            def indicator(r):
                return sum(bc(root,i)*(-1)**(i-r)*comb(i,r) for i in range(r,P))%p
            assert [indicator(r) for r in range(P)]==[int(root%P==r) for r in range(P)]
            count+=1
    print("Two-level sums and one-hot decodings",count)

def involution(c,p,z):
    return [(-1)**s.bit_count()*(pow(z,s.bit_count(),p)-
            sum(a for i,a in enumerate(c) if i&s==i))%p for s in range(len(c))]

def check_exchange():
    count=0
    for p,n in [(2,3),(3,3),(5,2)]:
        for c in product(range(p),repeat=2**n):
            for z in range(p):
                assert involution(involution(c,p,z),p,1-z)==list(c)
                count+=1
    print("Exchanges of coefficients and errors",count)

if __name__=='__main__':
    check_join()
    check_cycle()
    check_indicators()
    check_exchange()
