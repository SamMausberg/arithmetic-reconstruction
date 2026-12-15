"""Check the five-dimensional incidence table and all broken equality links."""

from itertools import product
from collections import deque


# GF(16) = GF(2)[t] / (t^4 + t + 1)
def mul(a, b):
    c = 0
    for i in range(4):
        if b & (1 << i):
            c ^= a << i
    for i in range(6, 3, -1):
        if c & (1 << i):
            c ^= 19 << (i - 4)
    return c


units = range(1, 16)
inverse = {a: next(b for b in units if mul(a, b) == 1) for a in units}


def rank(rows):
    basis = {}
    for row in rows:
        row = list(row)
        for i in range(5):
            if not row[i]:
                continue
            if i not in basis:
                basis[i] = [mul(t, inverse[row[i]]) for t in row]
                break
            row = [x ^ mul(row[i], y) for x, y in zip(row, basis[i])]
    return len(basis)


def unit(i):
    return tuple(int(i == j) for j in range(5))


def vec(i):
    return tuple((i >> j) & 1 for j in range(3))


def on(i, j):
    return (i & j).bit_count() % 2 == 0


def link():
    labels = range(1, 8)
    for a, b in product(labels, repeat=2):
        minimal = set()
        for l, r, z in product(labels, repeat=3):
            tests = (on(a, l), on(a, r), on(b, l), on(b, r), on(z, l), not on(z, r))
            if all(tests):
                minimal.add(6)
            if sum(tests) == 5:
                minimal.add(tests.index(False))
        assert (6 in minimal) == (a == b)
        assert a == b or minimal == set(range(6))
    print("49 endpoint assignments checked with full link and each missing comparison")


def test_table(copies):
    labels = range(1, 8)
    O, T, C, D, F = "o", "t", "C", "D", "Ainf"
    V = {
        O: [],
        T: [unit(i) for i in range(5)],
        C: [unit(i) for i in range(3)],
        D: [unit(3), unit(4)],
        F: [unit(4)],
    }
    pairs = [(F, D)]
    points = [i for i in labels for _ in range(copies)]
    lines = [j for j in labels for _ in range(copies)]
    # Distinct parameters separate even identical projective labels.
    columns = [(i, tuple(mul(k + 1, x) for x in vec(i))) for k, i in enumerate(points)]
    for k, (i, v) in enumerate(columns):
        V["P", k] = [v + (1, 0), unit(4)]
        pairs.append((F, ("P", k)))
    for j, w in enumerate(lines):
        A, S, H = ("A", j), ("S", j), ("H", j)
        V[A] = [(0, 0, 0, 1, j)]
        V[S] = V[C] + V[A]
        pairs.extend([(A, D), (A, S), (C, S), (A, H)])
        exclude = set()
        for k, (i, v) in enumerate(columns):
            vdot = 0 if on(i, w) else k + 1
            for l in range(len(lines)):
                if l != j and vdot:
                    exclude.add(mul(vdot, inverse[l ^ j]))
        scale = next(a for a in units if a not in exclude)
        V[H] = [
            unit(l)[:3] + (0, mul(inverse[scale], x)) for l, x in enumerate(vec(w))
        ] + V[A]
        for k, (i, v) in enumerate(columns):
            R = ("R", k, j)
            V[R] = [v + (1, j)]
            pairs.extend([(R, S), (R, ("P", k))])
            if on(i, w):
                pairs.append((R, H))
    low = {x: {O, x} for x in V}
    for a, b in pairs:
        low[b].add(a)
    low[T] = set(V)
    dim = {x: len(B) for x, B in V.items()}
    assert all(rank(B) == len(B) for B in V.values())
    distances = {}
    for x, y in product(V, repeat=2):
        a, b = dim[x], dim[y]
        c = max(a + b - 5, max(dim[z] for z in low[x] & low[y]))
        assert c == a + b - rank(V[x] + V[y]), (x, y)
        distances[x, y] = a + b - 2 * c
    graph = {x: [] for x in V}
    for v in low:
        for u in low[v] - {v}:
            path = [u]
            for _ in range(dim[v] - dim[u] - 1):
                t = len(graph)
                graph[t] = []
                path.append(t)
            path.append(v)
            for a, b in zip(path, path[1:]):
                graph[a].append(b)
                graph[b].append(a)
    for u in V:
        d = {u: 0}
        q = deque([u])
        while q:
            x = q.popleft()
            for y in graph[x]:
                if y not in d:
                    d[y] = 1 + d[x]
                    q.append(y)
        assert all(d[x] == distances[u, x] for x in V)
        if u == O:
            start = d
        if u == T:
            finish = d
    assert all(start[x] + finish[x] == 5 for x in graph)
    print(
        "Fano plane:",
        len(V),
        "original vertices,",
        len(graph),
        "graph vertices,",
        len(V) ** 2,
        "ordered dimensions checked",
    )


if __name__ == "__main__":
    link()
    test_table(1)
