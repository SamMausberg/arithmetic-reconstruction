"""Direct finite checks for the fifth paper. No third-party packages."""
from itertools import product, combinations_with_replacement


def digits(n, p, x):
    return [(x // (p ** i)) % p for i in range(n)]


def tables(p, n, polynomial):
    q = p**n
    def add(x,y):
        if not polynomial:
            return (x+y) % q
        return sum(((a+b)%p)*p**i for i,(a,b) in enumerate(zip(ds[x],ds[y])))
    def mul(x,y):
        if not polynomial:
            return x*y % q
        return sum((sum(ds[x][j]*ds[y][i-j] for j in range(i+1)) % p)*p**i
                   for i in range(n))
    ds = [digits(n,p,x) for x in range(q)]
    return tuple([[op(x,y) for y in range(q)] for x in range(q)] for op in (add,mul))


def copy_chart(p,n,x,y,times):
    if x == y == 0:
        return 0,0
    scale = 1
    while x%p == y%p == 0:
        x,y,scale = x//p,y//p,scale*p
    modulus = p**n//scale
    if x%p:
        slope = y*pow(x,-1,modulus)%modulus
        return x*scale, times[x][slope]%modulus*scale
    slope = x*pow(y,-1,modulus)%modulus
    return times[y][slope]%modulus*scale, y*scale


def modules(q, plane, add, times):
    # Enumerate spans independently in each ring, including the zero span.
    cyclic = {frozenset((times[t][x],times[t][y]) for t in range(q)) for x,y in plane}
    return {frozenset((add[a][c],add[b][d]) for a,b in u for c,d in v)
            for u,v in combinations_with_replacement(cyclic,2)}


def verify(p, maximum):
    previous = None
    for n in range(1, maximum+1):
        q = p**n
        A,M = tables(p,n,False)
        B,N = tables(p,n,True)
        plane = tuple(product(range(q),repeat=2))
        f = {v:copy_chart(p,n,*v,N) for v in plane}
        assert set(f.values()) == set(plane)
        if previous is not None:
            red = lambda v: tuple(u%(q//p) for u in v)
            assert all(red(f[x]) == previous[red(x)] for x in plane)
        for a,b in plane:
            i,j = f[a,b]
            for c,d in plane:
                k,l = f[c,d]
                assert (M[a][d] == M[b][c]) == (N[i][l] == N[j][k])
        detail = ''
        if q <= 16:
            first = modules(q,plane,A,M)
            other = modules(q,plane,B,N)
            assert {frozenset(f[x] for x in u) for u in first} == other
            detail = f', {len(first)} distinct submodules'
        if p == n == 2:
            assert A[1][1] == 2 and B[1][1] == 0
            assert all(f[x] == x for x in ((1,1),(1,0),(0,1)))
        print(f'p={p} n={n}, {q**4} ordered pairs{detail}')
        previous = f


if __name__ == '__main__':
    for p,maximum in ((2,5),(3,3),(5,2)):
        verify(p,maximum)
