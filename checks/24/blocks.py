"""KP first-order corrections and IA distances. Arithmetic is over the prime field."""
from itertools import product, combinations


def corrections(q, t, m):
    # For t <= 2, the first t+1 graphs needed inside B are a pair
    # of axes and, if t = 2, the diagonal. No extension-field arithmetic
    # is needed because the output constraints only use its vector space.
    assert t in (1, 2) and m >= 2*t
    n = 1+t+m
    vectors = list(product(range(q), repeat=n))
    points = [v for v in vectors if next((i for i in v if i),0)==1]
    values = list(product(range(q), repeat=m))[1:]
    pivot = lambda v: next(i for i,c in enumerate(v) if c)
    def quotient(x,j):
        u,v,w = x[t+1:2*t+1], x[2*t+1:3*t+1], x[3*t+1:]
        return (u if j == 0 else v if j == 1 else tuple((a-b)%q for a,b in zip(u,v)))+w
    def b(x,y):
        if any(y[t+1:]):
            return (0,)*m
        i = pivot(y)
        return x[:i]+x[i+1:t+1]+quotient(x,i)
    def choose(x):
        if any(x[:t+1]):
            return lambda y: y[t+1:]
        exceptional = [j for j in range(t+1) if not any(quotient(x,j))]
        assert len(exceptional)<=1
        j = exceptional[0] if exceptional else 0
        avoid = {tuple((-u*pow(y[j],-1,q))%q for u in b(x,y)) for y in points
                 if y[j] and not any(y[t+1:])}
        assert len(avoid) <= q**t
        g = next(v for v in values if v not in avoid)
        i = pivot(x)
        def evaluate(y):
            z = list(y[t+1:i]+y[i+1:])
            z.insert(pivot(g),0)
            return tuple((u+y[j]*v)%q for u,v in zip(z,g))
        return evaluate
    count = 0
    for x in points:
        a = choose(x)
        for y in points:
            if sum(u*v for u,v in zip(x,y))%q == 0:
                assert any((u+v)%q for u,v in zip(a(y),b(x,y)))
                count += 1
    print('KP q,d,m =',q,n-1,m, 'projective incidences', count)


def span(vectors):
    s = {0}
    for v in vectors:
        s |= {w^v for w in s}
    return frozenset(s)


def subspaces(n):
    # All reduced binary row echelon matrices, with the pivot on the left.
    for r in range(n+1):
        for pivots in combinations(range(n),r):
            free = [(i,j) for i,p in enumerate(pivots) for j in range(p+1,n) if j not in pivots]
            for word in range(2**len(free)):
                rows = [1 << j for j in pivots]
                for k,(i,j) in enumerate(free):
                    rows[i] |= ((word>>k)&1)<<j
                yield span(rows)


def dimension(s):
    return len(s).bit_length()-1


def distance(v,u):
    return dimension(v)+dimension(u)-2*dimension(v&u)


def check_splitting():
    blocks = list(subspaces(2))
    split = [frozenset(x+4*y+16*z for x,y,z in product(a,b,c))
             for a,b,c in product(blocks,repeat=3)]
    count = 0
    for v in subspaces(6):
        kernels = [frozenset(x for x in v if not x & mask) for mask in (3,12,48)]
        defect = sum(map(dimension,kernels))-dimension(span(set.union(set(),*kernels)))
        assert min(distance(v,u) for u in split)==dimension(v)-defect
        count += 1
    print('IA three two-dimensional blocks, subspaces and split choices',count,len(split))
    for q in [2,3,5,7]:
        for last in [(0,0,1),(1,1,0)]:
            # Compute the span of the three kernel lines over F_q.
            rows = [(1,0,0),(0,1,0),last]
            def size(r):
                return len({tuple(sum(a*b for a,b in zip(c,col))%q for col in zip(*r))
                            for c in product(range(q),repeat=len(r))})
            assert all(size(pair)==q*q for pair in combinations(rows,2))
            assert size(rows) == q**(2+last[-1])
        print('IA same projection ranks, distances 3 and 2 over F',q)
    coord = [span(1<<i for i in range(6) if (1<<i)&mask) for mask in range(64)]
    for v in subspaces(6):
        best = max(dimension({x&mask for x in v})+dimension({x&(~mask) for x in v})
                   -dimension(v) for mask in range(64))
        assert min(distance(v,u) for u in coord) == best
    print('IA best single cut verified for every binary subspace on six scalar blocks.')


if __name__ == '__main__':
    for case in ((2,1,2),(3,1,2),(5,1,2),(2,2,4),(3,2,4)):
        corrections(*case)
    check_splitting()
