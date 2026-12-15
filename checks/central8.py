"""Exhaustive checks of the symmetric matrix tests, using only Python."""

from collections import Counter
from itertools import product


# F_9 = F_3[i], i^2 = -1.  Encode a + bi as a + 3b.
F = range(9)


def encode(a, b):
    return a % 3 + 3 * (b % 3)


bar = [encode(x % 3, -(x // 3)) for x in F]
neg = [encode(-(x % 3), -(x // 3)) for x in F]
add = [[encode(x % 3 + y % 3, x // 3 + y // 3) for y in F] for x in F]
mul = [[encode((x % 3) * (y % 3) - (x // 3) * (y // 3),
               (x % 3) * (y // 3) + (x // 3) * (y % 3))
        for y in F] for x in F]
inv = [0] + [mul[x].index(1) for x in range(1, 9)]


def rank(rows):
    pivots = {}
    for row in rows:
        for j in range(len(row)):
            x = row[j]
            if not x:
                continue
            if j not in pivots:
                pivots[j] = [mul[inv[x]][a] for a in row]
                break
            row = [add[a][neg[mul[x][b]]] for a, b in zip(row, pivots[j])]
    return len(pivots)


def matmul(x, y):
    return tuple(add[mul[x[2 * i]][y[j]]][mul[x[2 * i + 1]][y[2 + j]]]
                 for i in range(2) for j in range(2))


def planes():
    # Use the split Hermitian matrix G = [0 I; I 0] in dimension four.
    # Mark the plane on the first two axes, then any subset of its ten lines.
    # The condition GX = X^t G and preservation of the plane give
    # X = [A B; 0 A^t] with B symmetric.  Only A enters the line conditions.
    lines = [(1, z) for z in F] + [(0, 1)]
    rows = [(neg[mul[bar[v]][u]], neg[mul[bar[v]][v]],
             mul[bar[u]][u], mul[bar[u]][v]) for u, v in lines]
    invertible_masks = set()
    unitary = []
    for a, b, c, d in product(F, repeat=4):
        A = (a, b, c, d)
        if mul[a][d] == mul[b][c]:
            continue
        mask = 0
        for j, (u, v) in enumerate(lines):
            r = add[mul[a][u]][mul[b][v]]
            s = add[mul[c][u]][mul[d][v]]
            if mul[r][bar[v]] == mul[s][bar[u]]:
                mask |= 1 << j
        invertible_masks.add(mask)
        conj = tuple(bar[x] for x in A)
        if matmul(conj, A) != (1, 0, 0, 1):
            continue
        for e, f, t in product(F, repeat=3):
            B = (e, f, f, t)
            left = matmul(conj, B)
            right = matmul(tuple(bar[x] for x in B), (a, c, b, d))
            if all(add[x][y] == 0 for x, y in zip(left, right)):
                unitary.append((mask, A + (e, f, t)))

    by_size = Counter()
    implications = forced = 0
    for subset in range(1 << len(lines)):
        possible = any(mask & subset == subset for mask in invertible_masks)
        lifts = [(mask, x) for mask, x in unitary if mask & subset == subset]
        assert bool(lifts) == possible
        if not possible:
            continue
        by_size[subset.bit_count()] += 1
        constraints = [row for j, row in enumerate(rows) if subset & (1 << j)]
        r = rank(constraints)
        assert rank(x for _, x in lifts) == 7 - r
        for j, row in enumerate(rows):
            observed = all(mask & (1 << j) for mask, _ in lifts)
            assert observed == (rank(constraints + [row]) == r)
            implications += 1
            forced += observed
    assert by_size == {0: 1, 1: 10, 2: 45, 3: 120, 4: 30}
    print("Isotropic plane in dimension four over F_9")
    print("unitary matrices preserving the plane", len(unitary))
    print("families", 1 << len(lines), "compatible", sum(by_size.values()))
    print("compatible by size", *[by_size[j] for j in range(len(lines) + 1)])
    print("implications", implications, "true", forced)


def characteristic_two():
    # F_4 with basis 1,w and w^2=w+1. After the first three markings
    # M = diag(X,X) where X is symmetric with upper entries a,b,d.
    # The graph of [[0,1],[1,1]] imposes XA=AX.
    times = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    sigma = [times[i][i] for i in range(4)]
    linear = 0
    unitary = set()
    for a, b, d in product(range(4), repeat=3):
        if a ^ b != d:
            continue
        linear += 1
        if (times[sigma[a]][a] ^ times[sigma[b]][b] == 1
                and times[sigma[d]][d] ^ times[sigma[b]][b] == 1
                and times[sigma[a]][b] == times[sigma[b]][d]):
            unitary.add((a, b, d))
    assert linear == 16 and unitary == {(j, 0, j) for j in range(1, 4)}
    print("Four summands over F_4")
    print("linear solutions", linear, "unitary solutions", len(unitary), "all scalar")


def norm_one(x, n):
    # Direct product of the conjugate symmetric matrix with the matrix.
    a, A, b, B, d, D = x
    off = b * b + B * B
    return ((a * a + A * A + off - 1) % n == 0
            and (d * d + D * D + off - 1) % n == 0
            and (a * b + A * B + b * d + B * D) % n == 0
            and (a * B - A * b + b * D - B * d) % n == 0)


def digits():
    # Input lines (1,0), (1,3) modulo 9. The first requires b = 0 mod 9.
    # Enumerate all such matrices modulo 27, test the second line directly,
    # and collect the actual reductions, before and after imposing unitarity.
    L1, L2, Y1, Y2 = set(), set(), set(), set()
    L3, Y3 = Counter(), Counter()
    rows = set()
    for a, A, d, D in product(range(27), repeat=4):
        for b, B in product(range(0, 27, 9), repeat=2):
            original = ((b + 3 * d - 3 * (a + 3 * b)) % 9 == 0
                        and (B + 3 * D - 3 * (A + 3 * B)) % 9 == 0)
            replacement = ((b + d - a - b) % 3 == 0
                           and (B + D - A - B) % 3 == 0)
            assert original == replacement
            if not original:
                continue
            x = (a, A, b, B, d, D)
            x1 = tuple(z % 3 for z in x)
            x2 = tuple(z % 9 for z in x)
            L1.add(x1)
            L2.add(x2)
            L3[x2] += 1
            if norm_one(x, 27):
                Y1.add(x1)
                Y2.add(x2)
                Y3[x2] += 1
                # Coordinates on S/pS in the basis of the three ideals.
                rows.add((encode(a, A), encode((d - a) // 3, (D - A) // 3),
                          encode(b // 9, B // 9)))
    assert rank(rows) == 3
    assert {x for x in L1 if norm_one(x, 3)} == Y1
    assert {x for x in L2 if norm_one(x, 9)} == Y2
    L2fib = Counter(tuple(z % 3 for z in x) for x in L2)
    Y2fib = Counter(tuple(z % 3 for z in x) for x in Y2)
    for L, Y in ((L2fib, Y2fib), (L3, Y3)):
        assert len(set(Y.values())) == 1
        assert set(L.values()) == {c * c for c in Y.values()}
    raw = sum(norm_one((a, A, 0, 0, d, D), 3)
              for a, A, d, D in product(range(3), repeat=4))
    assert raw == 16
    assert (len(Y1), len(Y2), Y3.total()) == (4, 36, 972)
    print("Two lines over Z[i]/27")
    print("linear images", len(L1), len(L2), L3.total())
    print("unitary images", len(Y1), len(Y2), Y3.total())
    print("unitary fibres", min(Y2fib.values()), min(Y3.values()))
    print("unitary solutions after reducing inputs first", raw)


if __name__ == "__main__":
    planes()
    characteristic_two()
    digits()
