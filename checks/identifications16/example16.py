"""The two tetrahedra, one transposition and one-dimensional repairs.

All spaces are actual sets of vectors in F_2^6.  The coordinate test
uses the usual criterion that the lattice be distributive, implemented
here by an independent adapted-basis count using membership patterns.
"""
from itertools import combinations

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def span(basis):
    space = {0}
    for x in basis:
        space |= {y ^ x for y in space}
    return frozenset(space)


def dimension(S):
    return len(S).bit_length()-1


def sumspace(spaces):
    return span(set().union(*spaces))


def meet(spaces):
    return frozenset.intersection(V, *spaces)


def table(K):
    return tuple((dimension(sumspace(part)), dimension(meet(part)))
                 for j in range(5) for part in combinations(K, j))


def coordinate(K):
    # Weight vectors by the number of spaces that contain them.
    # Greedy on a vector matroid gives a maximum-weight basis.
    total = 0
    basis = []
    wt = lambda x: sum(x in W for W in K)
    for x in sorted(V, key=wt, reverse=True):
        if x not in span(basis):
            basis.append(x)
            total += wt(x)
    return total == sum(map(dimension, K))


def neighbours(S):
    up = {span(S | {x}) for x in V-S}
    down = {frozenset(x for x in S if (x & y).bit_count() % 2 == 0)
            for y in V} - {S}
    return up | down


edges = tuple(combinations(range(4), 2))
a, b, c, d, e, f = (1 << j for j in range(6))
V = span([a, b, c, d, e, f])
H = span([c, d, f])
U = span([a, b, e])
K = tuple(span(1 << j for j, pair in enumerate(edges) if i not in pair)
          for i in range(4))
u = a ^ c ^ d ^ f


def swap(x):
    return x ^ (u if (x & (a ^ b ^ e ^ f)).bit_count() % 2 else 0)


assert all(swap(swap(x)) == x for x in V)
assert swap(a) == a ^ u and len({x for x in V if swap(x) == x}) == 32
L = K[:2] + tuple(frozenset(map(swap, S)) for S in K[2:])
assert L == (span([d, f, e]), span([c, f, b]), span([c, d ^ f, a ^ e]),
             span([d, c ^ f, a ^ b]))
assert table(K) == table(L)
assert coordinate(K) and not coordinate(L)
for A, expected in [(K, V), (L, H)]:
    assert sumspace([meet(t) for t in combinations(A, 2)]) == expected
    for triple in combinations(A, 3):
        assert coordinate(triple)
        if A == L:
            assert sumspace([meet(t) for t in combinations(triple, 2)]) == H
assert coordinate(L[:3] + (H,))
checked = 0
for i in range(4):
    for S in neighbours(L[i]):
        assert not coordinate(L[:i] + (S,) + L[i+1:])
        checked += 1
assert checked == 56
print("All 16 sum and intersection ranks agree, all eight triples are coordinate.")
print("Pair lines span dimensions 6 and 3. The second list is not coordinate.")
print("All 56 cost-one changes fail. Replacing the last member by H costs two and works.")

