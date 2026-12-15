"""Independent graph checks for complementary ranks, cliques and stars."""
from itertools import combinations, product, permutations
from functools import lru_cache
from math import comb
from random import Random

def components(n, edges):
    ids = list(range(n))
    for i, j in edges:
        a, b = ids[i], ids[j]
        ids = [a if x == b else x for x in ids]
    return ids

def assignments(n):
    return [tuple((i, n+j) for i, j in enumerate(p))
            for p in permutations(range(n))]

def graphs(n):
    cells = [(i, n+j) for i in range(n) for j in range(n)]
    paths = assignments(n)
    all_pairs = tuple(combinations(range(2*n), 2))
    maximal = 0
    for bits in range(1 << (n*n)):
        edges = {e for j, e in enumerate(cells) if (bits >> j) & 1}
        ids = components(2*n, edges)
        rank = sum(x in ids[:i] for i, x in enumerate(ids))
        assert rank == 2*n - len(set(ids))
        for i, j in all_pairs:
            larger = 2*n - len(set(components(2*n, edges | {(i,j)})))
            assert (ids[i] != ids[j]) == (larger >= rank+1)
        missing = set(cells)-edges
        costs = [set(t) - edges for t in paths]
        if all(costs) and all({e} in costs for e in missing):
            maximal += 1
            assert len({i for i, _ in missing})+len({j for _,j in missing}) == n+1
    assert maximal == comb(2*n, n-1)
    print(f'Side {n}: {1 << (n*n)} graphs, {maximal} maximal rejections, '
          f'{len(all_pairs) * (1 << (n*n))} rank queries')

def cliques():
    # Three colours, with two alternatives in the first, and two block indices.
    palette = [0,0,1,2]
    labels = [(i,j) for i in range(4) for j in range(4) if palette[i] < palette[j]]
    vertices = list(product(range(2), range(2), range(4)))
    clauses = []
    for group in combinations(vertices,6):
        mask = 0
        for (s,a,i),(t,b,j) in combinations(group,2):
            if s==t:
                if a!=b or palette[i]==palette[j]:
                    break
            elif palette[i] == palette[j]:
                if i!=j:
                    break
            elif palette[i] < palette[j]:
                mask |= 1 << ((2*a+b)*len(labels)+labels.index((i,j)))
        else:
            clauses.append(mask)
    guests = []
    for block in range(4):
        for i in range(2):
            mask = sum(1 << (block * len(labels)+labels.index(edge))
                       for edge in [(i,2),(i,3),(2,3)])
            guests.append(mask)
    # Equality as multisets of monomials checks counts for all Boolean inputs.
    assert sorted(clauses) == sorted(guests)
    print('Two sides: 8 clique monomials match with multiplicity on all 2^20 tables')

def perfect_count(choices):
    indices = sorted(range(len(choices)), key=lambda i: len(choices[i]))
    @lru_cache(None)
    def visit(i,left,right):
        if i==len(indices):
            return 1
        return sum(visit(i+1,left | 1<<a,right | 1<<b)
                   for a,b in choices[indices[i]]
                   if not ((left>>a)&1 or (right>>b)&1))
    return visit(0,0,0)

def stars(m,t,rng):
    # Column numbers 0..m-1 are centres. Each label then has m leaves.
    # Auxiliary columns are a separate cycle per label in the opposite part.
    def leaf(i,a):return m+a*m+i
    def cyc(i,a):return m*(t+1)+a*m+i
    extras = []
    for swap in [False,True]:
        for a in range(t):
            for j in range(m):
                cells = [(leaf(j,a),cyc(j,a)), (j,cyc((j+1)%m,a))]
                extras.append([pair[::-1] if swap else pair for pair in cells])
    cases = 80 if m==2 else 20
    for trial in range(cases):
        original = [[] for _ in range(m)]
        expected = 0
        for a,b in product(range(t),repeat=2):
            pick = [[] for _ in range(m)]
            for i,j,u in product(range(m), repeat=3):
                if trial == 0 or (trial > 1 and rng.randrange(3)):
                    pick[i].append((j,u))
                    original[i].append((leaf(j,a),leaf(u,b)))
            expected += perfect_count(pick)
        assert perfect_count(original+extras) == expected
    print(f'Stars: m={m}, t={t}, {cases} complete matching counts agree')

def gf16(a,b):
    r = 0
    while b:
        if b&1: r ^= a
        a <<= 1
        if a & 16: a ^= 19
        b >>= 1
    return r

def cosets():
    # U={0,1}. Every degree <4 polynomial has P=P0+(X²+X)P1.
    def quad(x):return gf16(x,x)^x
    cases = 0
    for a,b,c,d in product(range(16),repeat=4):
        for x in range(16):
            y = quad(x & ~1)
            assert quad(x)==y
            local = (a ^ gf16(c,y)) ^ gf16(b ^ gf16(d,y),x)
            direct = gf16(gf16(gf16(d,x)^c^d,x)^b^c,x)^a
            assert local == direct
            cases += 1
    print(f'Cosets over F_16: {cases} symbol evaluations agree')

if __name__ == '__main__':
    for n in range(1,4):
        graphs(n)
    cliques()
    rng=Random(157)
    for m,t in [(2,2),(2,3),(3,2)]:
        stars(m,t,rng)
    cosets()
