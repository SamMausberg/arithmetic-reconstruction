#!/usr/bin/env python3
"""Exact tests of the block obstructions for the factor model.

Python 3.10+, standard library, assertions enabled. Gram matrices are tested
by rational symmetric elimination. Each covariance has g groups of size L.
The tests certify the displayed completions and ranks. The paper rules out
other completions of smaller rank.
"""

from fractions import Fraction as Q
from functools import cache

if not __debug__:
    raise SystemExit("Assertions are required.")


def matrix(indices, entry):
    return [[entry(i, j) for j in indices] for i in indices]


def psd_rank(A):
    """Check positive semidefiniteness and return rank via Schur complements."""
    M = [[Q(x) for x in row] for row in A]
    n, r = len(M), 0
    for i in range(n):
        assert all(M[i][j] == M[j][i] for j in range(i))
    for i in range(n):
        pivot = M[i][i]
        assert pivot >= 0
        if pivot == 0:
            assert not any(M[i][i:])
            continue
        r += 1
        for j in range(i+1, n):
            a = M[i][j]/pivot
            if a:
                for h in range(j, n):
                    M[j][h] -= a*M[i][h]
    return r


def instance(g, L, verbose=False):
    p, m = g*L, g+L-3
    b, c = 2*g-3, 2*g-1
    D = b+L*c+1
    norm = 4*(g-1)
    assert norm == b+c and b < norm
    assert b-2*(g-2) > 0 and b-2*(g-1) < 0

    def gram(part, h, i, j):
        if i != j:
            return b if i//L == j//L else -2
        return b+h*c if i//L == part else b

    def cov(i, j):
        return D if i == j else gram(0, L, i, j)

    labels = list(range(p))
    assert psd_rank(matrix(labels, cov)) == p
    # Check the low-dimensional common vectors and both simplex sizes.
    U = matrix(range(g), lambda i, j: (-2 if i != j else norm if i == 0 else b))
    assert psd_rank(U) == g-1
    for h in (L-1, L):
        simplex = matrix(range(h), lambda i, j: c*(h*(i == j)-1))
        assert psd_rank(simplex) == h-1

    def witness(deleted=None):
        part = 0 if deleted is None else deleted//L
        h = L if deleted is None else L-1
        idx = [i for i in labels if i != deleted]
        G = matrix(idx, lambda i, j: gram(part, h, i, j))
        assert all(cov(i, i) > G[t][t] for t, i in enumerate(idx))
        assert all(cov(i, j) == G[t][u] for t, i in enumerate(idx)
                   for u, j in enumerate(idx) if t != u)
        assert psd_rank(G) == m + (deleted is None)
        return G

    witness()
    # Exhaust all deletions for small examples. Larger tests use one
    # representative per group, by within-group permutation symmetry.
    for v in (labels if p <= 20 else labels[::L]):
        witness(v)

    # Check that the comparison argument for the upper bound attains
    # equality. The reference deletes 0, then the other deletions pick
    # one representative from each remaining group.
    old = set(labels[1:])

    @cache
    def lifted_rank(indices):
        def lifted(i, j):
            return gram(0, L-1, i, j)+cov(0, i)*cov(0, j)
        return psd_rank(matrix(indices, lifted))

    remaining = old
    profile = []
    for i in labels[L::L]:
        same = {j for j in old-{i} if gram(0, L-1, j, j) == gram(i//L, L-1, j, j)}
        a = lifted_rank(tuple(sorted(same)))
        assert a == g-2
        # Fresh indices must be the ones not in the lifted span.
        assert i in remaining-same
        for j in remaining-same:
            assert lifted_rank(tuple(sorted(same | {j}))) == a+1
        if i == L:
            assert len(remaining-same) == 2*(m-a)+1
        else:
            t = lifted_rank(tuple(sorted(remaining|same)))-a
            assert t == 1
            assert len(remaining-same) == m-a+t
            # Intersection of spans is spanned by the surviving indices.
            assert lifted_rank(tuple(sorted(remaining))) - t == lifted_rank(tuple(sorted(remaining & same)))
        profile.append(len(remaining-same))
        remaining = remaining & same
    assert not remaining
    assert 1+sum(profile) == (a+2)*(m-a+1) == p
    assert (p == (m+3)**2//4) == (abs(g-L) <= 1)
    if verbose:
        print(f"g={g}, L={L}, within={b}, between=-2, variance={D}, split square={norm}, p={p}, m={m}")
        print(f"  Gram ranks {m+1} and {m}, coverage {profile}, lifted dimension a={a}.")


if __name__ == "__main__":
    for g in range(2, 7):
        for L in range(2, 7):
            instance(g, L, g == L)
    print("25 exact instances. Positivity, strict diagonal slack, ranks and equality profiles passed.")
