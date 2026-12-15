"""Finite checks for additive errors and prime-indexed additions. Python 3."""
from fractions import Fraction
from itertools import permutations, product


def check_product(elements, zero, one, add, neg, mul, basis):
    """Check all triples and all additive translates by a generating set."""
    n = len(elements)
    plus = {(x,y): add(x,y) for x,y in product(elements, repeat=2)}
    times = {(x,y): mul(x,y) for x,y in product(elements, repeat=2)}
    for x in elements:
        assert plus[x,zero] == x == times[x,one]
        assert plus[x,neg(x)] == zero == times[x,zero]
    for x,y in times:
        assert times[x,y] == times[y,x]
    gap = {}
    for a,x,y in product(elements, repeat=3):
        assert times[times[a,x],y] == times[a,times[x,y]]
        gap[a,x,y] = plus[times[a,plus[x,y]],neg(plus[times[a,x],times[a,y]])]
    for k in range(3):
        for xyz,d in gap.items():
            for b in basis:
                new = list(xyz)
                new[k] = plus[xyz[k],b]
                lhs = gap[tuple(new)]
                new[k] = b
                assert lhs == plus[d,gap[tuple(new)]]
    return set(gap.values()), Fraction(sum(v != zero for v in gap.values()), n**3)


def arithmetic(p,dim,law):
    points = tuple(product(range(p), repeat=dim))
    def vector(x): return tuple(t % p for t in x)
    def addition(x,y): return vector(t+s for t,s in zip(x,y))
    def negation(x): return vector(-t for t in x)
    def multiply(x,y): return vector(law(*x,*y))
    basis = [tuple(int(i==j) for i in range(dim)) for j in range(dim)]
    return check_product(points,points[0],basis[0],addition,negation,multiply,basis)


def examples():
    for p in (3,5):
        _, density = arithmetic(p,2,lambda a,u,b,v: (a*b, u*v + a*a*v + b*b*u))
        assert density == Fraction(p-1,p)**3
        print(f"F{p}^2 nonzero error fraction {density}")
    # F4 = F2[z]/(z^2+z+1), with the monomial basis encoded by bits.
    def binary(x,y):
        a,u = x >> 1, x & 1
        b,v = y >> 1, y & 1
        ab = (a if b&1 else 0) ^ ((a<<1) if b&2 else 0)
        if ab & 4:
            ab ^= 7
        return 2*ab + ((u*v) ^ (u*bool(b)) ^ (v*bool(a)))
    _, density = check_product(range(8),0,2,int.__xor__,int,binary,(1,2,4))
    assert density == Fraction(3,16)
    print(f"F4 x F2 nonzero error fraction {density}")
    values, _ = arithmetic(3,3,lambda a,b,u,c,d,v: (a*c, b*c*(1+v)+d*a*(1+u), a*a*v+c*c*u+u*v))
    assert values == {(0,b,u) for b,u in product(range(3),repeat=2)}
    print(f"F3^3 distinct error values {len(values)}")


def alternative_additions():
    # R = F2[s,t]/(s,t)^2, coefficients of 1,s,t in increasing bit order.
    def mul(a,b): return (b if a&1 else 0) ^ (a&6 if b&1 else 0)
    R = range(8)
    count = height3 = 0
    found = False
    for a,b,c in product(R,repeat=3):
        g = [0,a,b,a^b,c,c^a,c^b,c^a^b]
        if any(g[mul(mul(x,x),y)] != mul(x,g[y]) for x,y in product(R,repeat=2)):
            continue
        def gap(x,y): return g[mul(x,y)]
        def plus(x,y): return x ^ y ^ gap(x,y)
        if any(len({plus(x,y) for y in R}) != 8 for x in R):
            continue
        if any(plus(x,plus(y,z)) != plus(plus(x,y),z) for x,y,z in product(R,repeat=3)):
            continue
        assert all(mul(x,y)==0 for x,y in product(g,repeat=2))
        assert all(gap(x,y)==0 for x,y in product(g,repeat=2))
        count += 1
        height3 += any(gap(x,y) for x,y in product(g,R))
        if (a,b,c)==(2,4,0):
            assert plus(1,1)==2 and plus(2,2)==0 and gap(1,gap(1,1))==4
            found = True
    assert found
    print(f"F2[s,t]/(s,t)^2 additions {count}, with nonzero triple product {height3}")


def fields():
    # Product cycles through 1 have six choices of generator.
    both = only_last = 0
    for perm in permutations(range(2,8)):
        cycle = (1,) + perm
        def m(x,y): return cycle[(cycle.index(x)+cycle.index(y))%7] if x and y else 0
        D = {(a,x,y): m(a,x^y)^m(a,x)^m(a,y) for a,x,y in product(range(8),repeat=3)}
        # For permutations of F2^3, biadditivity follows from the
        # missing cubic coefficient, checked here by basis expansion.
        bits = [[i for i in (1,2,4) if x&i] for x in range(8)]
        for (a,x,y),d in D.items():
            check = 0
            for i,j in product(bits[x],bits[y]):
                check ^= D[a,i,j]
            assert d == check
        if all(D[a^b,x,y]==D[a,x,y]^D[b,x,y] for a,x,y in D for b in (1,2,4)):
            both += 1
            assert not any(D.values())
        else:
            only_last += 1
    assert (both,only_last) == (48,672)
    print(f"F2^3 cyclic products fixing one {both//6} fields, {only_last//6} other laws")


def valuation(x,p):
    assert x
    x = Fraction(x)
    n,d = x.numerator,x.denominator
    v = 0
    while n%p==0: n,v = n//p,v+1
    while d%p==0: d,v = d//p,v-1
    return v


def amplification():
    total = 0
    for p,h in product((2,3,5,7,11),range(1,17)):
        lam = Fraction(1+p**h)
        def phi(x,d=1): return x*lam**(d*valuation(x,p)) if x else Fraction(0)
        def plus(x,y): return phi(phi(x,-1)+phi(y,-1))
        def copies(x,n):
            if n==1: return x
            y = copies(plus(x,x),n//2)
            return plus(x,y) if n%2 else y
        r = h.bit_length()
        z = Fraction(1,p)
        for i in range(r): z *= z
        gap = copies(z,p)-p*z
        assert valuation(gap,p)==h+1-2**r<=0
        sample = plus(plus(1,p-1),-p)
        assert sample == p**(h+1)*lam**h
        assert valuation(copies(sample*z,p**(2**r-h-1)),p)==0
        total += 1
    print(f"prime and precision pairs {total}")


if __name__=="__main__":
    examples()
    alternative_additions()
    fields()
    amplification()
