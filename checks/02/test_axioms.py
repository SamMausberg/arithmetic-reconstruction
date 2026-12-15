"""Python 3.10+. Finite checks for How much of a law can we remove?"""
from itertools import product


def steiner(n):
    v=3**n
    pts=list(product(range(3),repeat=n))
    enc={a:i for i,a in enumerate(pts)}
    op=[[v if x==y else enc[tuple((-a-b)%3 for a,b in zip(x,y))]
         for y in pts]+[enc[x]] for x in pts]+[list(range(v+1))]
    for a,b in product(range(v+1),repeat=2):
        sub={a,b,op[a][b],v}
        assert all(op[x][y] in sub for x,y in product(sub,repeat=2))
        assert all(op[op[x][y]][z]==op[x][op[y][z]] for x,y,z in product(sub,repeat=3))
    assoc=tarski=0
    for x,y,z in product(range(v+1),repeat=3):
        fail=op[op[x][y]][z]!=op[x][op[y][z]]
        t=op[x][op[y][op[z][op[x][y]]]]!=z
        assert t==fail
        assoc+=fail
        tarski+=t
    assert assoc==tarski==v*(v-1)*(v-3)
    print(f"order={v+1}: failed triples={assoc}/{(v+1)**3} ({assoc/(v+1)**3:.4%})")

def red(a,g):
    while a.bit_length()>=g.bit_length():
        a ^= g << (a.bit_length()-g.bit_length())
    return a

def mul(a,b):
    c=0
    while b:
        if b&1:
            c ^= a
        b >>= 1
        a <<= 1
    return c

def lcmp(a,b):
    x,y=a,b
    while y:
        x,y=y,red(x,y)
    q=0
    while a:
        bit=1 << (a.bit_length()-x.bit_length())
        a ^= x << (bit.bit_length()-1)
        q ^= bit
    return mul(q,b)

def carlitz(n):
    L=1
    for k in range(1,n+1):
        L=mul(L,(1<<(2**k))^2)
    return L

def allmonic(D):
    return range(2,1<<(D+1))

def dimension_audit():
    L=1
    for D in range(1,11):
        for g in range(1<<D,1<<(D+1)):
            L=lcmp(L,g)
        assert L==carlitz(D)
    print('LCM matched every binary monic polynomial through degree 10.')
    for d in range(2,11):
        P=2^mul(2,carlitz(d-1))
        assert red(P,4)==2
        assert red(P^2,carlitz(d-1))==0
        g=1
        for _ in range(d):
            g=mul(g,3)
        assert red(P^2,g)!=0
    print('All nine boundary examples fix the dual generator and fail at 1+t.')

def weak_count():
    # For each generator X mod g, inspect every square-zero y in F2[X]/g.
    # The LCM degree counts constraints on H=P-X, including H=0 mod X^2.
    # These probes are a subset of the algebras in the theorem.
    for D in range(4,11):
        cap=2*sum(2**i for i in range(1,D//2+1))
        L=4
        nils=0
        for g in allmonic(D):
            for y in range(1,1<<(g.bit_length()-1)):
                if red(mul(y,y),g):
                    continue
                nils+=1
                x,z=g,y
                while z:
                    x,z=z,red(x,z)
                a=g
                q=0
                while a:
                    bit=1<<(a.bit_length()-x.bit_length())
                    a ^= x << (bit.bit_length()-1)
                    q ^= bit
                L=lcmp(L,q)
        assert L==carlitz(D//2) and 2*(L.bit_length()-1)==cap
        print(f'D={D}: {nils} nonzero square-zero pairs with first input X, lcm degree {L.bit_length()-1}')

def mincost(d):
    # Uncapped test dimension. Compare all useful residue degree, length pairs
    # whose cost could improve on the explicit construction.
    target=2*sum(f*(d//f) for f in range(1,d+1))
    choices={}
    for g in range(1,target//2+1):
        for r in range(1,min(d,target//(2*g))+1):
            m=sum(1<<(f-1) for f in range(1,d+1) if g%f==0 and r>=d//f)
            if m:
                choices[m]=min(choices.get(m,target+1),2*g*r)
    best={0:0}
    for m,c in choices.items():
        for a,b in tuple(best.items()):
            if b+c<=target:
                best[a|m]=min(best.get(a|m,target+1),b+c)
    assert best[(1<<d)-1]==target
    return target

def triangular():
    mats=list(product(range(2),repeat=3))
    def times(x,y):
        a,b,c=x
        d,e,f=y
        return (a*d,(a*e+b*f)%2,c*f)
    e=(1,0,0)
    f=(0,1,1)
    assert times(e,e)==e and times(f,f)==f
    assert times(e,f)==(0,1,0) and times(f,e)==(0,0,0)
    def cube(x):
        return times(times(x,x),x)
    assert cube(times(e,f))!=times(cube(e),cube(f))
    assert all(cube(times(x,y))==times(cube(x),cube(y)) for x,y in product(mats,repeat=2)
               if times(x,y)==times(y,x))
    print('The triangular pair distinguishes ordinary from commuting products over F2.')

if __name__=='__main__':
    for n in range(1,5):
        steiner(n)
    dimension_audit()
    weak_count()
    print('Uncapped minimum total dimensions for d=3..14:',[mincost(d) for d in range(3,15)])
    triangular()
