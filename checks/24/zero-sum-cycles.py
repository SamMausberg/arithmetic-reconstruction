"""Exact binary ranks on the new zero-sum cycle examples in §28."""

from itertools import chain
from functools import lru_cache


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def check(mu):
    q = 2**(mu+1)-1
    d,step = q-1,(q+1)//2
    P = list(range(1,step+1))
    S = [2**j for j in range(mu+1)]

    def unit(i,j):
        return 1 << (q*i+j%q)

    def zero_sum(i,J):
        return [unit(i,J[0]) ^ unit(i,x) for x in J[1:]]

    spaces=[zero_sum(i,range(q)) for i in range(4)]
    for graph in (lambda j:(j,j,j,j),lambda j:(j,2*j,j,2*j),
                  lambda j:(j,j+step,j+step,2*j),
                  lambda j:(j,j+1,j+step,2*(j+step)),
                  lambda j:(j,j+1,(j+1)*step,j)):
        def vector(j):
            return sum(unit(i,a) for i,a in enumerate(graph(j)))
        spaces.append([vector(j)^vector(0) for j in range(1,q)])
    spaces.append([x for i,positions in enumerate((P,P,S,S)) for x in zero_sum(i,positions)])

    @lru_cache(None)
    def r(*labels):
        return rank(chain.from_iterable(spaces[i] for i in labels))

    def omit(*axes):
        return [k for k in range(4) if k not in axes]

    def extra(ij, g, h):
        i, j = divmod(ij, 10)
        A = omit(i, j)
        return r(*A, 4 + g, 4 + h) - r(*A, 4 + g)

    assert r(*range(10)) == r(0, 1, 2, 3) == 4 * d
    for g in range(4, 9):
        assert r(g) == d
        assert all(r(*omit(i), g) == 4 * d for i in range(4))
    p = [r(*omit(i), 9) - 3 * d for i in range(4)]
    assert sum(p) == r(9) and p == [(step-1), (step-1), mu, mu]
    table = [
        (2, 1, 0),
        (13, 1, 0),
        (12, 2, 0),
        (3, 2, 1),
        (2, 3, 2),
        (23, 3, 1),
        (13, 3, 2),
        (1, 4, 3),
        (12, 4, 1),
        (3, 4, 0),
        (23, 4, 2),
    ]
    deltas = [extra(*test) for test in table]
    assert [i for i, v in enumerate(deltas) if v] == []
    assert [
        extra(i, g, 5) for i, g in [(1, 0), (23, 0), (2, 0), (23, 1), (1, 2), (1, 3)]
    ] == [(step-1), mu, (step-1), mu, 2 * (step-1), (step-1) + 1]
    if mu <= 4:
        all_ranks = [r(*(i for i in range(10) if (b >> i) & 1)) for b in range(1024)]
        for b in range(1024):
            for i in range(10):
                for j in range(i):
                    a, c = b | (1 << i), b | (1 << j)
                    assert (
                        all_ranks[a] + all_ranks[c] >= all_ranks[b] + all_ranks[a | c]
                    )
    for L in range(20):
        slack = step-1 + (2**L*(L-1)+1)-2**L*mu
        assert slack >= 0 and ((slack == 0) == (L in (mu-1,mu)))
    print("D", d, "p", (step-1), "s", mu, "v", 1, "graph discrepancies", sum(deltas))


if __name__ == "__main__":
    for m in range(1, 8):
        check(m)

