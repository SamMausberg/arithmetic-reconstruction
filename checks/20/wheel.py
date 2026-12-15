"""The six-vertex weighted wheel, using exact finite-field arithmetic.

For each admissible monic quadratic, enumerate rim diagonals d1,d2.
The recurrence uses only the wheel entries and the rank bound. Compare
the resulting completions with the roots and the proposed kernel basis.
For orders 2, 3 and 4 independently enumerate every diagonal with every
set of paid deletions. All fields use the same labelled wheel.

Run with Python 3.8 or later. No external packages are needed.
"""

from itertools import combinations, permutations, product


class Field:
    """Prime fields and F_4 with 0,1,a,a^2 encoded as 0,1,2,3."""

    def __init__(self, order):
        self.elements = range(order)
        if order == 4:
            # a^2 = a+1, so addition is xor and a^3 = 1.
            self.add = lambda x, y: x ^ y
            self.mul = lambda x, y: 1 + (x+y-2) % 3 if x and y else 0
        else:
            self.add = lambda x, y: (x+y) % order
            self.mul = lambda x, y: (x*y) % order
        self.neg = [next(y for y in self.elements if self.add(x, y) == 0)
                    for x in self.elements]
        self.inv = {x: next(y for y in self.elements if self.mul(x, y) == 1)
                    for x in self.elements if x}
        self.sub = lambda x, y: self.add(x, self.neg[y])
        self.div = lambda x, y: self.mul(x, self.inv[y])

    def total(self, values):
        out = 0
        for value in values:
            out = self.add(out, value)
        return out

    def rank(self, matrix):
        pivots = {}
        for entries in matrix:
            row = entries[:]
            for i in range(len(row)):
                if not row[i]:
                    continue
                if i not in pivots:
                    pivots[i] = [self.div(x, row[i]) for x in row]
                    break
                row = [self.sub(x, self.mul(row[i], y))
                       for x, y in zip(row, pivots[i])]
        return len(pivots)


def wheel(weights):
    h = [[0]*6 for _ in range(6)]
    for i, weight in enumerate(weights):
        j = (i+1) % 5
        h[i][j] = h[j][i] = weight
        h[i][5] = h[5][i] = 1
    return h


def completed(h, diagonal):
    keep = [i for i, d in enumerate(diagonal) if d is not None]
    return [[diagonal[i] if i == j else h[i][j] for j in keep] for i in keep]


def exhaustive(field, h):
    """Test all (order+1)^6 line choices directly by elimination."""
    solutions = set()
    best_paid = 6
    for diagonal in product([*field.elements, None], repeat=6):
        matrix = completed(h, diagonal)
        rank = field.rank(matrix)
        if len(matrix) < 6:
            best_paid = min(best_paid, 6-len(matrix)+rank)
        else:
            assert rank >= 3
            if rank == 3:
                solutions.add(diagonal)
    assert best_paid == 4
    return solutions


def deletion_certificates(field, h):
    """For s=1,2,3 each deletion leaves an induced path on 5-s vertices.

    Its first rows against its last columns give a triangular minor
    of size 4-s for any diagonal. Costs with s >= 4 are immediate.
    """
    def induced(path):
        return all(bool(h[i][j]) == (b == a+1)
                   for (a, i), (b, j) in combinations(enumerate(path), 2))

    for s in (1, 2, 3):
        for keep in combinations(range(6), 6-s):
            assert any(induced(path) for path in permutations(keep, 5-s))
    # Pay the hub and rim vertices 0 and 2. The only remaining edge is 34.
    witness = (None, 0, None, h[3][4], h[3][4], None)
    assert field.rank(completed(h, witness)) == 1


def by_recurrence(field, w, h):
    """Enumerate all rank-three completions without using p, q or roots.

    For any rim diagonal, three consecutive rows against the next three
    columns give a nonsingular triangular minor. For rank three, the rim
    kernel has dimension two. An element is determined by its coordinates
    at 0 and 1. Normalize those coordinates and solve rows 1 and 2.
    The hub forces both kernel vectors to sum to zero, fixing position 4.
    """
    add, sub, mul, div = field.add, field.sub, field.mul, field.div
    solutions = {}
    for d1, d2 in product(field.elements, repeat=2):
        d = [None, d1, d2, None, None]
        v = [(1, 0), (0, 1)]
        for i in (1, 2):
            v.append(tuple(div(sub(field.neg[mul(w[i-1], v[i-1][j])],
                                   mul(d[i], v[i][j])), w[i]) for j in (0, 1)))
        v.append(tuple(field.neg[field.total(u[j] for u in v)] for j in (0, 1)))
        # Consecutive restrictions in a full two-dimensional kernel are
        # independent. In particular none can be zero.
        if v[4] == (0, 0):
            continue
        for i in (0, 3, 4):
            neighbors = [add(mul(w[i-1], v[i-1][j]), mul(w[i], v[(i+1) % 5][j]))
                         for j in (0, 1)]
            j = 0 if v[i][0] else 1
            d[i] = div(field.neg[neighbors[j]], v[i][j])
            if any(add(mul(d[i], v[i][k]), neighbors[k]) for k in (0, 1)):
                break
        else:
            # R y = 1 has a unique solution with y0=y1=0. A rank-preserving
            # border then has hub diagonal equal to the sum of y.
            y = [0, 0]
            for i in (1, 2, 3):
                value = sub(sub(1, mul(w[i-1], y[i-1])), mul(d[i], y[i]))
                y.append(div(value, w[i]))
            diagonal = tuple(d + [field.total(y)])
            assert field.rank(completed(h, diagonal)) == 3
            t = v[2][1]
            assert t not in solutions
            solutions[t] = (diagonal, v)
    return solutions


def verify(order):
    field = Field(order)
    add, sub, mul, neg = field.add, field.sub, field.mul, field.neg
    counts = [0, 0, 0]
    enumerated = 0
    for p, q in product(field.elements, repeat=2):
        delta = (1, 1, neg[q], sub(sub(p, 1), q), 1)
        if 0 in delta:
            continue
        weights = [field.inv[x] for x in delta]
        h = wheel(weights)
        deletion_certificates(field, h)
        solutions = by_recurrence(field, weights, h)
        roots = {t for t in field.elements if add(mul(add(t, p), t), q) == 0}
        assert set(solutions) == roots
        for t, (_, v) in solutions.items():
            r = sub(sub(1, p), t)
            assert v == [(1, 0), (0, 1), (neg[1], t), (r, neg[t]), (neg[r], neg[1])]
            for i, (a, b) in enumerate(v):
                c, d = v[(i+1) % 5]
                assert sub(mul(a, d), mul(b, c)) == delta[i]
        counts[len(roots)] += 1
        if order <= 4:
            assert exhaustive(field, h) == {d for d, _ in solutions.values()}
            enumerated += (order+1)**6

    # The forbidden roots are 0 and -1. Count unordered pairs of the others,
    # allowing repetitions, and count irreducible monic quadratics.
    assert counts == [order*(order-1)//2, order-2, (order-2)*(order-3)//2]
    assert sum(counts) == (order-1)**2
    print(f"{order:5}  {sum(counts):7}  {counts[0]:7}  {counts[1]:8}  "
          f"{counts[2]:9}  {enumerated:17}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable verification.")
    print("Weighted wheel over finite fields, grouped by rank-three completion count")
    print("order  wheels     none  one root  two roots  fully enumerated")
    for size in (2, 3, 4, 5, 7, 11, 13, 17, 19):
        verify(size)
    print("All orders use the two-parameter search. Orders 2, 3, 4 also enumerate all line choices.")
    print("Every tested wheel has minimum cost 4 among nonempty paid deletions.")
    print("Every ordinary rank-three completion corresponds to exactly one root.")
