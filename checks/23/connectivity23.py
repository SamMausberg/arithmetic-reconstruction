"""Finite tests for HC. All arithmetic is rational or modulo 1000003.

For ranks a successful test certifies a minor. The sampling of graphs
checks for transcription errors and is not a proof for arbitrary graphs.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb
from random import Random

P = 1_000_003
rng = Random(230121)
assert all(P % d for d in range(2, 1001))


def rank(rows):
    pivot = {}
    for row in rows:
        row = list(row)
        for j in range(len(row)):
            a = row[j] % P
            if not a:
                continue
            if j in pivot:
                for i, b in pivot[j].items():
                    row[i] -= a * b
            else:
                inv = pow(a, -1, P)
                pivot[j] = {i: (v * inv) % P for i, v in enumerate(row) if v % P}
                break
    return len(pivot)


def deficiency(n, E, k):
    """Maximise the integral sum over disjoint fragments by a subset recurrence."""
    nbr = [0] * n
    for i, j in E:
        nbr[i] |= 1 << j
        nbr[j] |= 1 << i
    full = (1 << n) - 1
    union = [0] * (1 << n)
    weight = [0] * (1 << n)
    for mask in range(1, 1 << n):
        low = mask & -mask
        union[mask] = union[mask-low] | nbr[low.bit_length()-1]
        outside = union[mask] & ~mask
        if outside | mask != full:
            weight[mask] = max(0, k-outside.bit_count())

    @cache
    def best(mask):
        if not mask:
            return 0
        low = mask & -mask
        rest = mask-low
        x = rest
        val = 0
        while True:
            val = max(val, weight[x | low] + best(rest ^ x))
            if x == 0:
                return val
            x = (x-1) & rest
    return best(full)


def nullity(p, E, eps, dims):
    n = len(p)
    start = [sum(dims[:i]) for i in range(n)]
    rows = []
    for i, j in E:
        a = [0] * sum(dims)
        assert len(p[i]) == dims[j] and len(p[j]) == dims[i]
        a[start[i]:start[i]+dims[i]] = p[j]
        a[start[j]:start[j]+dims[j]] = [eps*x for x in p[i]]
        rows.append(a)
    return sum(dims) - rank(rows)


def form_row(u, v, eps):
    if eps == 1:
        return [u[0]*v[0], u[0]*v[1]+u[1]*v[0], u[1]*v[1]]
    return [u[0]*v[1]-u[1]*v[0]]


def minimum_cut_rank(p, E, eps):
    n = len(p)
    return min(rank(form_row(p[i], p[j], eps) for i, j in E
                    if ((mask >> i) ^ (mask >> j)) & 1 == 0)
               for mask in range(1 << (n-1)))


def exact_coin(n, c, r):
    return sum(comb(r, s)*max(0, n-c*s) for s in range(r+1)) / 2**r


def tables():
    pairs = 0
    for a in range(2, 17):
        for b in range(a, 25):
            N, k = a*b, 2*a*b
            c = Q(N, a+b-1)
            # One more toss has decreasing expected gain. Test the far endpoint.
            last = exact_coin(N, c, k-1)
            assert last <= Q(1, 2)
            if N in (4, 6):
                print(f'a={a} b={b} final expected deficit = {last}')
            for i in range(a+1):
                for j in range(b+1):
                    assert (a-i)*(b-j) <= max(N-c*(i+j), 0)
            delta = Q(1, 2*a)-Q(a+1, 4*a*b)
            assert 0 <= delta < Q(1, 2)
            assert a*delta+(1-2*delta)*Q(a*(a+1), 2*k) <= Q(1, 2)
            assert Q(b*(b+1),2*k)-(b-1)*delta+Q(k-1,2)*delta**2 <= Q(7,16)
            pairs += 1
    print('Coin, rectangle and delay estimates for', pairs, 'dimension pairs')


def graph_tests():
    cases = cut = 0
    for n in (9, 10, 11):
        for rep in range(24):
            p = [[rng.randrange(P) for _ in range(2)] for i in range(n)]
            E = [e for e in combinations(range(n), 2) if rng.randrange(24) <= rep]
            t = deficiency(n, E, 8)
            for eps in (1, -1):
                z = nullity(p, E, eps, [2]*n)
                assert 2*z <= max(8, t)
                if t == 0:
                    assert z == 4 - minimum_cut_rank(p, E, eps)
                    cut += 1
                cases += 1
    print('Signed nullity bounds', cases, 'with', cut, 'cut formula checks')
    count = 0
    for a,b,n,reps in [(1,2,7,32),(1,3,9,32),(2,2,10,32),(2,3,13,12)]:
        h = n//2
        for rep in range(reps):
            p = [[rng.randrange(P) for _ in range(a if i<h else b)] for i in range(n)]
            E = [e for e in product(range(h), range(h,n)) if rng.randrange(reps)<=rep]
            t = deficiency(n, E, 2*a*b)
            z = nullity(p, E, 1, [b]*h+[a]*(n-h))
            assert 2*z <= max(2*a*b, t)
            count += 1
    print('Rectangular nullity bounds', count)


def joining_edges():
    # Two K_8,8 patterns joined by a matching. The first four surviving
    # observations use 3 forward and 1 inverse test, as in section 7.
    m = 8
    blocks = list(product(range(m),range(m,2*m))) + list(product(range(2*m,3*m),range(3*m,4*m)))
    join = [(2*m+i, m+i) for i in range(3)] + [(0,3*m)]
    join += [(2*m+i, m+i) for i in range(3,7)]
    assert len({x for edge in join for x in edge}) == 16
    p = [[rng.randrange(P),rng.randrange(P)] for _ in range(4*m)]
    ns = [nullity(p, blocks+join[:j], 1, [2]*(4*m)) for j in range(9)]
    assert ns == [max(4,8-j) for j in range(9)]
    print('Nullities with 0 through 8 matching edges', *ns)
    # Independent tests with common kernel R diag(1,2).
    tests = [((1,0),(0,1)), ((0,1),(1,0)), ((1,1),(2,-1))]
    assert rank([[a*b for a in u for b in v] for u,v in tests]) == 3
    assert all(u[0]*v[0]+2*u[1]*v[1]==0 for u,v in tests)
    for t in (0,1):
        assert -Q(4*t,1+t)+Q(6*t,1+2*t)==0
        assert -Q(4,(1+t)**2)+Q(6,(1+2*t)**2)!=0
    print('The two inverse-test roots are simple.')


if __name__ == '__main__':
    tables()
    graph_tests()
    joining_edges()
