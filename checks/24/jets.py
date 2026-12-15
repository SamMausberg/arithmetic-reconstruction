"""MC. Compute low terms from minors themselves over prime fields."""
from itertools import combinations, product, chain
from math import comb


def rank(rows, p):
    basis = {}
    for row in rows:
        a = {k: v % p for k, v in row.items() if v % p}
        while a:
            k = min(a)
            v = a[k]
            if k not in basis:
                r = pow(v, -1, p)
                basis[k] = {i: j*r % p for i, j in a.items()}
                break
            for i, j in basis[k].items():
                z = (a.get(i, 0) - j*v) % p
                if z:
                    a[i] = z
                else:
                    a.pop(i, None)
    return len(basis)


def jets(n, h, d, s):
    # Expand along the diagonal at I_h + 0. A coordinate records the
    # two surviving index sets. Distinct such minors are independent.
    for a, b in product(combinations(range(n), d), repeat=2):
        v = {}
        labels = set(a).intersection(b, range(h))
        for k in range(max(0, d-s), len(labels)+1):
            for deleted in combinations(labels, k):
                i = tuple(x for x in a if x not in deleted)
                j = tuple(x for x in b if x not in deleted)
                v[i, j] = (-1)**sum(a.index(x)+b.index(x) for x in deleted)
        if v:
            yield v


def verify(n, h, s, p):
    orders = range(s, h-s+1)
    spaces = {d: list(jets(n, h, d, s)) for d in orders}
    dim = comb(n, s)**2
    assert all(rank(space,p) == dim for space in spaces.values())
    for d, e in combinations(orders, 2):
        first = next((i for i in range(1,s+1) if (comb(d,i)-comb(e,i)) % p), s+1)
        codim = comb(n,s-first)**2 if first <= s else 0
        assert rank(spaces[d]+spaces[e],p) == dim + codim
    for k in range(1, len(orders)+1):
        for D in combinations(orders,k):
            rows = list(chain.from_iterable(spaces[d] for d in D))
            columns = [{i:comb(d,i) for i in range(s+1)} for d in D]
            mixture = rank(rows+[{((),()):1}], p) == rank(rows,p)
            criterion = rank(columns+[{0:1}],p) == rank(columns,p)
            assert mixture == criterion, (n,h,s,p,D)
    return len(orders), comb(len(orders),2), 2**len(orders)-1


if __name__ == '__main__':
    cases = [verify(n,h,s,p) for n in range(2,8) for h in range(2,n+1)
             for s in range(1,h//2+1) for p in (2,3,5,7)]
    print('N = 2..7, 2 <= h <= N, 1 <= s <= h/2, p = 2,3,5,7')
    print('Single orders, pair intersections, mixtures verified:', *map(sum,zip(*cases)))
    # At h=2, s=1, order 2 the truncated binomial is 1 in F_2.
    # The determinant alone cannot give the constant observation.
    v = list(jets(2,2,2,1))
    assert rank(v+[{((),()):1}],2) == 2 and comb(2,1)%2 == 0
    print('Outside the stable range the binomial test can fail at N = 2.')
