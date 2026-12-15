"""Small finite checks for the two layers of point and hyperplane lattices.

Run with Python 3.10+. No third-party packages. Enumerate leading matrices
including singular ones, then solve the higher coefficient equations by
elimination. A separate loop directly tests all 3 by 3 matrices over F2[u]/u².
These checks concern finite lattice and gauge calculations only.
"""

from itertools import product


class Field:
    def __init__(self, q):
        assert q in (2, 3, 4)
        self.q = q
        self.p = 2 if q == 4 else q
        self.K = range(q)
        self.add = [[(a ^ b) if q == 4 else (a + b) % q for b in self.K]
                    for a in self.K]

        def times(a, b):
            if q != 4:
                return a * b % q
            # 2 denotes z, with z² = z+1.
            v = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
            return v ^ (7 if v & 4 else 0)

        self.mul = [[times(a, b) for b in self.K] for a in self.K]
        self.neg = [next(b for b in self.K if self.add[a][b] == 0)
                    for a in self.K]
        self.inv = [0] + [next(b for b in self.K if times(a, b) == 1)
                          for a in range(1, q)]
        self.frob = [times(a, a) if q == 4 else a for a in self.K]

    def dot(self, a, b):
        r = 0
        for x, y in zip(a, b):
            r = self.add[r][self.mul[x][y]]
        return r

    def rank(self, rows):
        pivots = {}
        for row in rows:
            row = list(row)
            for i, a in enumerate(row):
                if a == 0:
                    continue
                if i not in pivots:
                    pivots[i] = [self.mul[self.inv[a]][b] for b in row]
                    break
                row[i:] = [self.add[b][self.mul[self.neg[a]][c]]
                           for b, c in zip(row[i:], pivots[i][i:])]
        return len(pivots)


def rows(field, x):
    """Rows on the coefficient vector of G, grouped by degree.

    A W row is w G sigma(v), where v runs over a basis of ker(w).
    A P row is f G sigma(v), where f runs over the annihilator of v.
    """
    N = len(x)
    z = (0,) * N
    a = (1,) + z[1:]
    b = (field.neg[1],) + z[1:]
    nx = tuple(field.neg[t] for t in x)
    e = [(a, z, z), (z, a, z), (z, z, a)]
    W, P = [], []
    for i in range(3):
        for j in range(3):
            if i != j:
                W.append((e[i], e[j]))
                P.append((e[j], e[i]))
    W.extend([((a, b, z), (a, a, z)), ((a, b, z), e[2]),
              ((z, a, b), (z, a, a)), ((z, a, b), e[0]),
              ((a, z, nx), (x, z, a)), ((a, z, nx), e[1])])
    P.extend([((a, b, z), (a, a, a)), ((z, a, b), (a, a, a)),
              ((a, z, nx), (x, z, a)), (e[1], (x, z, a))])

    def expansion(pairs):
        result = [[] for _ in range(N)]
        for w, v in pairs:
            for s in range(N):
                row = [0] * (9 * N)
                for i, j, h, t in product(range(3), range(3), range(s + 1), range(s + 1)):
                    k = s - h - field.p * t
                    if k >= 0:
                        index = 9 * k + 3 * i + j
                        coeff = field.mul[w[i][h]][field.frob[v[j][t]]]
                        row[index] = field.add[row[index]][coeff]
                result[s].append(row)
        return result
    return expansion(W), expansion(P)


def gauge(field, N):
    units = list(product(field.K, repeat=N))
    units = [a for a in units if a[0]]

    def times(a, b):
        return tuple(field.dot(a[:i+1], b[i::-1]) for i in range(N))

    def sigma(a):
        return tuple(field.frob[a[i // field.p]] if i % field.p == 0 else 0
                     for i in range(N))

    ident = (1,) + (0,) * (N - 1)
    factors, stabilizer = set(), 0
    for a in units:
        inv = next(b for b in units if times(a, b) == ident)
        factors.add(times(inv, sigma(a)))
        stabilizer += sigma(a) == a
    assert len(factors) * stabilizer == len(units)
    assert stabilizer == field.p - 1
    return len(factors)


def leading_check(field):
    """Every nonzero leading matrix passing the frame equations is invertible.

    For the P test, a zero column on a given direction is allowed here.
    A nonzero image has to span that direction. This is necessary before
    we use invertibility to impose all higher P equations.
    """
    W, P = rows(field, (0,))
    count = 0
    for g in product(field.K, repeat=9):
        if not any(g):
            continue
        count += 1
        for block in (W[0], P[0]):
            if all(field.dot(row, g) == 0 for row in block):
                assert field.rank([g[:3], g[3:6], g[6:]]) == 3
    return count


def classes(field, x):
    N, q = len(x), field.q
    W, P = rows(field, x)
    orbit = gauge(field, N)
    by_precision = {}
    result = []
    for d in range(2 * N):
        total = 0
        for b in range(d + 1):
            h = max(0, N - b)
            j = max(0, N + b - d)
            m = max(h, j)
            equations = sum(W[:h], []) + sum(P[:j], [])
            rank = field.rank(equations)
            rank_zero = field.rank([row[9:] for row in equations])
            # Subtract all solutions with zero leading matrix.
            raw = q ** (9 * N - rank) - q ** (9 * (N - 1) - rank_zero)
            assert raw % orbit == 0
            count = raw // orbit
            expected = (field.p - 1) * q ** (8 * (N - m))
            if x[0] != field.frob[x[0]] or any(x[1:m]):
                expected = 0
            assert count == expected
            by_precision[h, j] = raw
            total += count
        result.append(total)
    return result, by_precision


def direct_binary(x, target):
    """Enumerate all matrices over F2[u]/u², with x=0 or x=u.

    The entries of every input direction and normal are 0 or 1 modulo u,
    so sigma sends the lists of basis vectors to binary vectors.
    """
    tallies = dict.fromkeys(target, 0)
    tested = 0
    for a, b, c, d, e, f, g, h, i in product(range(4), repeat=9):
        tested += 1
        if not ((a | b | c | d | e | f | g | h | i) & 1):
            continue
        # Common obstructions from the three coordinate planes and points.
        off = b | c | d | f | g | h
        if off & 1:
            continue
        w = off | (a ^ b ^ d ^ e) | (e ^ f ^ h ^ i) | (c ^ ((i & 1) * x))
        v = off | (a ^ b ^ c ^ d ^ e ^ f) | (d ^ e ^ f ^ g ^ h ^ i) | (c ^ ((i & 1) * x))
        for s, t in tallies:
            if w % (2 ** s) == 0 and v % (2 ** t) == 0:
                tallies[s, t] += 1
    assert tallies == target
    return tested


if __name__ == "__main__":
    leading = direct = 0
    for q in (2, 3, 4):
        field = Field(q)
        leading += leading_check(field)
        for x in [(0, 0), (0, 1), (1, 0, 1)] + ([(2, 0)] if q == 4 else []):
            counts, target = classes(field, x)
            print(f"q={q} N={len(x)} x={x} classes={counts}")
            if q == 2 and len(x) == 2:
                direct += direct_binary(2 * x[1], target)
    print(f"nonzero leading matrices={leading}, binary matrices with repetitions={direct}")
