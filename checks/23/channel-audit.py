"""Reproducible checks for the channel audit, independent of manuscript source.

All rank certificates are nonzero minors modulo a fixed prime. This checks
particular instances of the proposed construction, not the general theorem.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb
from random import Random

P = 2**31 - 1
rng = Random(0x4772026)
statistics = Counter()


def random_vector(n):
    return [rng.randrange(1, P) for _ in range(n)]


def scale(v, a):
    return [x * y % P for x, y in zip(v, a, strict=True)]


def rank(columns):
    basis = {}
    for v in columns:
        while True:
            pivot = next((i for i, x in enumerate(v) if x), None)
            if pivot is None:
                break
            x = v[pivot]
            if pivot not in basis:
                inverse = pow(x, -1, P)
                basis[pivot] = [(y * inverse) % P for y in v]
                break
            v = [(y - x * z) % P for y, z in zip(v, basis[pivot])]
    return len(basis)


def powers(generators, L):
    g = len(generators)
    s = -1
    while comb(s + 1 + g, g) + comb(s + 2 + g, g) <= L:
        s += 1
    if s < 0:
        return 0, []
    Y = []
    for r in range(s + 2):
        for indices in combinations_with_replacement(range(g), r):
            v = [1] * L
            for j in indices:
                v = scale(v, generators[j])
            Y.append(v)
    return comb(s + g, g), Y


def layers(v, offset, n):
    return [0] * offset + v + [0] * (n - offset - len(v))


def check(K, edges, L, T):
    # DSU. Transmitters 0..K-1, receivers K..2K-1.
    comp = list(range(2 * K))
    chord_sources = []
    for i, j in edges:
        a, b = comp[K + i], comp[j]
        if a == b:
            chord_sources.append(j)
        else:
            comp = [a if x == b else x for x in comp]
    vertices = sorted(set(comp))
    g = Counter(comp[j] for j in chord_sources)
    demands = [(comp[i], comp[K + i]) for i in range(K)]
    loops = {u for u, v in demands if u == v}
    a = max((g[u] for u in loops), default=0)
    # First threshold at which the strict upper level set is bipartite.
    for b in range(max(g.values(), default=0) + 1):
        high = {u for u in vertices if g[u] > b}
        colors = None
        nodes = sorted(high)
        for choices in product(range(2), repeat=len(nodes)):
            trial = dict(zip(nodes, choices))
            if all(u == v or u not in high or v not in high or
                   trial[u] != trial[v] for u, v in demands):
                colors = trial
                break
        if colors is not None:
            break
    c = max(a, b)
    assert not any(g[u] > c for u in loops)
    statistics['networks'] += 1
    statistics['odd-cycle'] += int(b > 0)
    statistics['loop'] += int(a > 0)
    statistics['tree loop'] += int(any(g[u] == 0 for u in loops))
    statistics['mixed'] += int(a > 0 and any(u not in loops for u in g))
    n = L * T
    A = {u: [random_vector(L) for _ in range(g[u])] for u in vertices}
    codes = {u: powers(A[u], L) for u in g}
    pair_size = min((2 * codes[u][0] for u in loops if g[u]), default=L)
    scalar_size = min([L // 2] + [codes[u][0] for u in g if g[u] <= c])
    d = (T // 2) * pair_size + (T % 2) * scalar_size
    if a == 0 and (b == 0 or T % 2 == 0):
        assert d == n // 2
        statistics['parity only'] += 1
    X, Y = {}, {}
    for u in vertices:
        if g[u] == 0:
            X[u] = Y[u] = [random_vector(n) for _ in range(d)]
            continue
        X[u], Y[u] = [], []
        for j in range(0, T - 1, 2):
            if u in loops:
                for r in (j, j + 1):
                    vectors = [layers(v, r * L, n) for v in codes[u][1]]
                    X[u].extend(vectors[:pair_size // 2])
                    Y[u].extend(vectors)
            else:
                slopes = random_vector(L)
                for k in range(L):
                    v = [int(i == k) for i in range(L)]
                    Y[u].append(layers(v + scale(v, slopes), j * L, n))
                for _ in range(pair_size):
                    v = random_vector(L)
                    X[u].append(layers(v + scale(v, slopes), j * L, n))
        if T % 2:
            if g[u] <= c:
                vectors = [layers(v, n - L, n) for v in codes[u][1]]
            else:
                offset = colors[u] * (L // 2)
                vectors = [layers([1], n - L + offset + k, n)
                           for k in range(L // 2)]
            X[u].extend(vectors[:scalar_size])
            Y[u].extend(vectors)
    for u in vertices:
        assert len(X[u]) == d and len(Y[u]) <= n - d
        assert rank(X[u]) == d and rank(Y[u]) == len(Y[u])
        assert rank(Y[u] + X[u]) == len(Y[u])
        # Every normalized tree link is identity, other links scalar on blocks.
        for Aij in A[u]:
            assert rank(Y[u] + [scale(x, Aij * T) for x in X[u]]) == len(Y[u])
            statistics['chord checks'] += 1
    for u, v in demands:
        D = random_vector(L) * T  # identical on every layer!
        assert rank(Y[v] + [scale(x, D) for x in X[u]]) == len(Y[v]) + d
        statistics['decoding checks'] += 1
    return a, b, n - 2 * d


def odd_skew():
    """An auxiliary two-dimensional witness that b(graph(C5)) = 5."""
    D = [(0, 0, 0, 0), (1, 0, 0, 1), (0, 0, 0, 1),
         (0, 1, 1, 0), (1, 0, 0, 0)]
    A = [[Fraction((D[i][2 * p + q] - D[j][2 * p + q])
                   if (i - j) % 5 in (1, 4) else 0)
          for j in range(5) for q in range(2)]
         for i in range(5) for p in range(2)]
    det = 1
    for i in range(10):
        j = next(j for j in range(i, 10) if A[j][i])
        if j != i:
            A[i], A[j] = A[j], A[i]
            det = -det
        det *= A[i][i]
        for j in range(i + 1, 10):
            t = A[j][i] / A[i][i]
            A[j] = [a - t * b for a, b in zip(A[j], A[i])]
    assert det == 1
    print('Two-fold C5 auxiliary commutator, exact determinant =', det)


def complete_signs():
    # Check the average bound exactly by coefficients of the deficits.
    for K in range(3, 80):
        tree = {(0, j) for j in range(1, K)}
        tree |= {(i, 1) for i in range(K) if i != 1}
        tree |= {(1, 2), (2, 0)}
        chords = [(i, j) for i in range(K) for j in range(K)
                  if i != j and (i, j) not in tree]
        assert len(tree) == 2 * K - 1
        assert len(chords) == K * K - 3 * K + 1
        weights = Counter()
        for i, j in chords:
            weights.update([0, 1, 2, i])
            if i == 1:
                weights.update([0, 2])
            if j != 0:
                weights.update([0, j])
        assert sum(weights.values()) == 6 * len(chords)
    print('Tree averaging coefficients verified for 3 <= K <= 79.')


def graphs():
    for K in (2, 3, 4):
        all_edges = [(i, j) for i in range(K) for j in range(K) if i != j]
        for mask in range(1, 2**len(all_edges)):
            edges = [e for j, e in enumerate(all_edges) if mask & 2**j]
            for L, T in ((2, 2), (3, 1), (5, 2), (8, 3)):
                check(K, edges, L, T)
        print(f'All {2**len(all_edges)-1} nonempty labeled graphs K={K} passed at four block shapes.', flush=True)
    # Cyclically shifted complete bipartite components create an odd conflict cycle.
    for m in (2, 3):
        K = 3 * m
        edges = [(i, j) for i in range(K) for j in range(K)
                 if (i // m) == (1 + j // m) % 3]
        for L in (3, 6, 11):
            for T in range(1, 5):
                a, b, loss = check(K, edges, L, T)
                assert (a, b) == (0, (m-1)**2)
                assert bool(loss) == bool(T % 2)
    # One 3+3 component with internal demand, one 2+2 without one,
    # and desired edges both ways between them. Mixed pair construction.
    K = 5
    edges = [(i, j) for i in range(K) for j in range(K)
             if i != j and ((i in (0, 3, 4)) == (j in (0, 1, 2)))]
    for L in (4, 5, 11, 20, 26):
        for T in range(1, 5):
            a, b, loss = check(K, edges, L, T)
            assert (a, b) == (3, 0)
    for K in range(3, 10):
        edges = [(i, (i + j) % K) for i in range(K) for j in (-1, 1)]
        for L, T in ((4, 2), (5, 3), (7, 4)):
            a, b, loss = check(K, edges, L, T)
            assert (a, b) == (K % 2, 0)
    print('Targeted cyclic, mixed-component and odd-cycle networks passed.')
    print(dict(statistics))


if __name__ == '__main__':
    odd_skew()
    complete_signs()
    graphs()
