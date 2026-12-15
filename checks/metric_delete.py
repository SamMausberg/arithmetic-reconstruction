"""All 27 single-label deletions from a two-link path, in GF(16)."""

from metric11 import rank, unit, mul, vec, inverse, units
from itertools import product


def dot(w, v):
    return mul(w[0], v[0]) ^ mul(w[1], v[1]) ^ mul(w[2], v[2])


def scale(a, v):
    return tuple(mul(a, x) for x in v)


def add(a, b):
    return tuple(x ^ y for x, y in zip(a, b))


def delete(skip):
    lines = range(4)
    tests = {
        (i, j): not (i >= 3 and j % 2 == 1)
        for j in lines
        for i in (j // 2, j // 2 + 1, 3 + j // 2)
    }
    P, I = vec(1), vec(2)
    points = range(5)
    kind = skip[0]
    if kind == "T":
        broken = min(skip[1] - 1, skip[1] - 3 if skip[1] >= 3 else 0)
    else:
        broken = skip[-1] // 2
    exceptj = skip[-1] if kind in ("A", "S") else None
    pts = {0: P, 1: P if broken == 1 else I, 2: I}
    rows = {}
    lifts = {}
    for t in range(2):
        x, y = pts[t], pts[t + 1]
        z = 3 + t
        j = 2 * t
        pts[z] = vec(4)
        if t != broken or skip == ("T", 1):
            rows[j] = vec(2) if x == P else vec(1)
            rows[j + 1] = vec(4)
        elif kind in ("H", "S", "A"):
            other = j + 1 if skip[-1] == j else j
            rows[other] = vec(4)
            pts[z] = vec(4) if other == j + 1 else vec(3)
            if kind != "H":
                rows[exceptj] = (1, 2, 3)
        elif kind == "R":
            rows[j] = rows[j + 1] = vec(4)
            if skip[1] == z:
                pts[z] = vec(4) if skip[-1] == j else vec(3)
            else:
                rows[skip[-1]] = vec(1) if skip[1] == t else vec(2)
                pts[z] = vec(3) if skip[-1] == j + 1 else vec(4)
        else:
            rows[j] = rows[j + 1] = vec(4)
    v = {}
    if exceptj is not None:
        for (i, j), yes in tests.items():
            if j != exceptj:
                continue
            v[i] = scale(mul(1 if yes else 2, inverse[dot(rows[j], pts[i])]), pts[i])

    def new(p):
        return next(
            scale(a, p)
            for a in units
            if scale(a, p) not in list(v.values()) + list(lifts.values())
        )

    for i in points:
        if skip != ("T", i) and i not in v:
            v[i] = new(pts[i])
    for i, j in tests:
        if skip == ("T", i):
            p = (P if j < 2 else I) if i == 1 else (vec(3) if j % 2 == 0 else vec(4))
            lifts[i, j] = new(p)
        else:
            lifts[i, j] = v[i]
    invalid = {0, 1}
    if exceptj is not None:
        invalid.update(dot(rows[exceptj], x) for x in lifts.values())
    alpha = {}
    for j in lines:
        alpha[j] = 0 if j == exceptj else next(a for a in units if a not in invalid)
        invalid.add(alpha[j])
    beta = {j: (1 if j == exceptj else a) for j, a in alpha.items()}
    O, T, C, D, F = "o", "t", "C", "D", "Ainf"
    V = {
        O: [],
        T: [unit(i) for i in range(5)],
        C: [unit(i) for i in range(3)],
        D: [unit(3), unit(4)],
        F: [unit(4)],
    }
    pairs = [(F, D)]
    for i, x in v.items():
        V["T", i] = [x + (1, 0), unit(4)]
        pairs.append((F, ("T", i)))
    for j in lines:
        A, S, H = ("A", j), ("S", j), ("H", j)
        V[A] = [(0, 0, 0, 1, alpha[j])]
        V[S] = V[C] + [(0, 0, 0, 1, beta[j])]
        pairs.extend([(A, D), (A, S), (C, S), (A, H)])
        if H != skip:
            w = rows[j]
            lam = (
                1
                if j == exceptj
                else next(
                    a
                    for a in units
                    if all(
                        dot(w, x) != mul(a, beta[k] ^ alpha[j])
                        for (i, k), x in lifts.items()
                        if k != j
                    )
                )
            )
            V[H] = [
                unit(l)[:3] + (0, mul(inverse[lam], a)) for l, a in enumerate(w)
            ] + V[A]
        for (i, k), x in lifts.items():
            if j != k:
                continue
            R = ("R", i, j)
            V[R] = [x + (1, beta[j])]
            pairs.extend([(R, S), (R, ("T", i))])
            if tests[i, j]:
                pairs.append((R, H))
    V.pop(skip, None)
    low = {x: {O, x} for x in V}
    for a, b in pairs:
        if a in V and b in V:
            low[b].add(a)
    low[T] = set(V)
    dim = {x: len(b) for x, b in V.items()}
    for x, y in product(V, repeat=2):
        a, b = dim[x], dim[y]
        c = max(a + b - 5, max(dim[z] for z in low[x] & low[y]))
        assert c == a + b - rank(V[x] + V[y]), (skip, x, y, c)
    return len(V) ** 2


missing = [("T", i) for i in [1, 3, 4]] + [(x, j) for x in "ASH" for j in range(4)]
missing += [("R", i, j) for j in range(4) for i in (j // 2, j // 2 + 1, 3 + j // 2)]
print(
    len(missing),
    "deletions,",
    sum(delete(x) for x in missing),
    "ordered dimensions checked",
)
