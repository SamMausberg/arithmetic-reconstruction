"""Independent finite checks for the pivot and Sidon arguments.

Brute force all matrices of order 3 modulo diagonal translation, and all
symmetric matrices of order 4 modulo diagonal translation. For the formula
part enumerate every set of clauses on three variables, omitting tautologies.
"""

from functools import reduce
from itertools import combinations, product
from operator import xor


def bits(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def rank(rows):
    pivots = {}
    for r in rows:
        while r:
            if r.bit_length() not in pivots:
                pivots[r.bit_length()] = r
                break
            r ^= pivots[r.bit_length()]
    return len(pivots)


def matrices(n):
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j and (n < 4 or i < j)]
    for mask in range(1 << len(pairs)):
        rows = [0]*n
        for pos in bits(mask):
            i, j = pairs[pos]
            rows[i] |= 1 << j
            if n == 4:
                rows[j] |= 1 << i
        yield rows


def check_pivots(n):
    count = 0
    m = 1 << n
    for A in matrices(n):
        M = [[A[i] ^ (d & (1 << i)) for i in range(n)] for d in range(m)]
        ranks = [rank(M[d]) for d in range(m)]
        pieces = {}
        for r, c in product(range(m), repeat=2):
            b = r.bit_count()
            if c.bit_count() != b:
                continue
            for v in range(m):
                if v & ~(r & c):
                    continue
                # Generate every linear combination of pivot rows.  Reading
                # these combinations by their restriction to C inverts K.
                table = {}
                for mask in range(m):
                    if not mask & ~r:
                        row = reduce(xor, (M[v][i] for i in bits(mask)), 0)
                        table[row & c] = mask
                if len(table) < (1 << b):
                    continue
                forbidden = set()
                for i in bits((m-1)^r):
                    for j in bits((m-1)^c):
                        scope = (1 << i) | (1 << j)
                        for d in range(m):
                            if d & ~scope:
                                continue
                            row = M[v | d][i]
                            predicted = reduce(xor,(M[v | d][k] for k in bits(table[row & c])),0)
                            if (row ^ predicted) >> j & 1:
                                forbidden.add((scope, d))
                piece = {d for d in range(m) if d & (r & c) == v and
                         all(d & mask != a for mask, a in forbidden)}
                assert piece == {d for d in range(m) if d & (r & c) == v and ranks[d] == b}
                pieces.setdefault((r, c), set()).update(piece)
        for (r, c) in pieces:
            if r & c:
                continue
            for budget in range(r.bit_count(), n + 1):
                union = set()
                for (R, C), P in pieces.items():
                    if R & r == r and C & c == c and R.bit_count() <= budget:
                        union.update(P)
                assert union == {d for d in range(m) if ranks[d] <= budget}
                count += 1
    print(f"order {n}, disjoint pivots with budgets checked: {count}")


def sidon(S):
    return len({x ^ y for x,y in combinations(S,2)}) == len(S)*(len(S)-1)//2


def formulas():
    n = 3
    literals = range(2*n)  # literal i has complement i^1
    clauses = [(i,j) for i in literals for j in literals if i <= j and i^1 != j]
    families = set()
    for mask in range(1 << len(clauses)):
        formula = [clauses[i] for i in bits(mask)]
        def true(i, a):
            return (a >> (i//2) ^ i) & 1
        models = tuple(a for a in range(1 << n)
                       if all(true(i,a) or true(j,a) for i,j in formula))
        if not models:
            continue
        families.add(models)
        reach = [{i} for i in literals]
        for i,j in formula:
            reach[i^1].add(j)
            reach[j^1].add(i)
        for i,j in product(literals,repeat=2):
            if i in reach[j]:
                reach[j].update(reach[i])
        toggles = {sum(1 << (j//2) for j in reach[i] if i in reach[j]) for i in literals}
        assert len(toggles) <= n
        seen = {models[0]}
        for _ in models:
            seen.update({a ^ b for a in seen for b in toggles if a ^ b in models})
        assert len(seen) == len(models)
    count = best = 0
    for cols in product(range(1 << n),repeat=n):
        images = [reduce(xor,(cols[i] for i in bits(d)),0) for d in range(1 << n)]
        for F in families:
            S = {images[d] for d in F}
            if sidon(S):
                best = max(best,len(S))
                assert len(S) <= n + 1
                count += 1
    print(f"3-bit models: {len(families)} nonempty families, {count} Sidon images,"
          f" maximum size {best}")


def code():
    # The extended binary simplex code, with complement-of-cycle graph.
    C = [sum((((i & a).bit_count() + b) % 2) << i for i in range(8))
         for a in range(8) for b in range(2)]
    assert min(x.bit_count() for x in C if x) == 4
    edges = [(1<<i)|(1<<j) for i,j in combinations(range(8),2) if 1<j-i<7]
    for a,b in combinations(range(256),2):
        if not (a & b) and min(a.bit_count(),b.bit_count()) >= 2:
            assert any(a & e and b & e for e in edges)
    S = [x | sum(1 << (8+i) for i,e in enumerate(edges) if x & e == e) for x in C]
    assert sidon(S)
    prefix = S[0]
    for x,y in zip(S, S[1:]):
        prefix ^= x ^ y
        assert prefix == y
    print(f"graph of products with {len(edges)} edges: {len(C)} points form a Sidon set")


if __name__ == '__main__':
    for n in (3,4):
        check_pivots(n)
    formulas()
    code()
