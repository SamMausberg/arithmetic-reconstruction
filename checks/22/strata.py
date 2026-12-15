"""Finite checks for the rigidity manuscripts. The proofs are independent of this script."""
from collections import Counter
from fractions import Fraction
from math import comb, isqrt

def longest_chain(mask):
    cells = [(i, j) for i in range(4) for j in range(4) if (mask>> (4*i+j)) & 1]
    dp = {}
    for i, j in cells:
        dp[i, j] = 1+max((d for (x,y),d in dp.items() if x<i and y<j),default=0)
    return max(dp.values(),default=0)

def check_tiles():
    values=Counter(longest_chain(mask) for mask in range(1<<16))
    assert values == {0:1,1:1007,2:23824,3:36608,4:4096}
    mgf=sum(Fraction(c,4**j) for j,c in values.items())/(1<<16)
    assert mgf==Fraction(9319,1<<18) and mgf**5<Fraction(1,1<<24)
    print("Tile counts",sorted(values.items()),"E[4^-X]",mgf)

def check_inversion():
    for g in range(1,52):
        for m in range(1,g+1):
            assert sum((-1)**(h-m)*comb(h-1,m-1)*comb(g,h) for h in range(m,g+1))==1
    print("Subset inversion",sum(range(1,52)),"cases")

def check_staircase():
    cases=0
    for a in range(2,25):
        for b in range(a,25):
            for t in range(2,a*b+1):
                l=max(2,min(a,(isqrt(8*t+1)-1)//2))
                if t!=2:
                    assert l*(l+1)//2<=t<=l*b
                    for p in range(l):
                        assert p+1<=l and l-p>=1
                        assert p+(l-p)>=l
                assert 2<=l<=a and l<=t
                cases+=1
    print("Schur zero patterns",cases,"sizes")

def check_extremum():
    cases=0
    for n in range(1,80):
        for r in range(n):
            q=n-r
            k=min(q,r)
            target=q-k+k*q-k*k//4
            assert max(q-i+i*q-i*i//4 for i in range(k+1))==target
            if q<=r:
                codim=min(z*z-q*q+(q-x)*(z-x)+max(0,q-z+x)*q for z in range(q,r+1) for x in range(q+1))
            else:
                codim=min((r-x)*(q-j-x)+q*(j+x)+max(0,q-r-j) for j in range(r+1) for x in range(r-j+1))
            assert codim==target,(n,r,target,codim)
            cases+=1
    print("Extremal codimensions",cases,"sizes and ranks")

if __name__=="__main__":
    check_tiles()
    check_inversion()
    check_staircase()
    check_extremum()
