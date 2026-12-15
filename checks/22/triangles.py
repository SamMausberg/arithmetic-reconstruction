"""Small exact checks for the rigidity, integer sampling and degree arguments.

Requires only the Python standard library. Run with python3 triangles.py.
"""

from fractions import Fraction
from itertools import product
from random import Random


def determinant_mod_prime(matrix, prime):
    """Gaussian elimination with row swaps, including the empty minor."""
    rows = [row[:] for row in matrix]
    size = len(rows)
    result = 1
    for col in range(size):
        pivot = next((i for i in range(col, size) if rows[i][col] % prime), None)
        if pivot is None:
            return 0
        if pivot != col:
            rows[col], rows[pivot] = rows[pivot], rows[col]
            result = -result
        result = result * rows[col][col] % prime
        inverse = pow(rows[col][col], -1, prime)
        for i in range(col + 1, size):
            factor = rows[i][col] * inverse % prime
            for j in range(col, size):
                rows[i][j] = (rows[i][j] - factor * rows[col][j]) % prime
    return result


def check_scaled_lu():
    """Recover all parameters of P = diag(t) L U by bordered minors."""
    rng = Random(31)
    primes = (2, 3, 5, 7, 11, 13, 65537, 2147483647)
    checked = 0
    for p, n, _ in product(primes, range(1, 12), range(8)):
        t = [rng.randrange(1, p) for _ in range(n)]
        lower = [[rng.randrange(p) if i > j else int(i == j)
                  for j in range(n)] for i in range(n)]
        upper = [[rng.randrange(p) if i < j else int(i == j)
                  for j in range(n)] for i in range(n)]
        matrix = [[t[i] * sum(lower[i][k] * upper[k][j] for k in range(n)) % p
                   for j in range(n)] for i in range(n)]

        def minor(rows, cols):
            return determinant_mod_prime([[matrix[i][j] for j in cols]
                                          for i in rows], p)

        delta = [minor(range(a), range(a)) for a in range(n + 1)]
        for i, j in product(range(n), repeat=2):
            if i == j:
                actual = delta[i + 1] * pow(delta[i], -1, p) % p
                expected = t[i]
            elif i < j:
                num = minor(range(i + 1), [*range(i), j])
                actual = num * pow(delta[i + 1], -1, p) % p
                expected = upper[i][j]
            else:
                num = minor([*range(j), i], range(j + 1)) * delta[i]
                actual = num * pow(delta[j] * delta[i + 1], -1, p) % p
                expected = lower[i][j]
            assert actual == expected, (p, n, i, j, actual, expected)
            checked += 1
    print(f"Verified {checked:,} scaled LU coordinates over {len(primes)} prime fields.")


def check_tiles():
    """Enumerate all longest increasing chains in a four by four bit tile."""
    counts = [0] * 5
    for mask in range(1 << 16):
        length = [[0] * 5 for _ in range(5)]
        for i, j in product(range(1, 5), repeat=2):
            bit = (mask >> (4 * (i - 1) + j - 1)) & 1
            length[i][j] = max(length[i - 1][j], length[i][j - 1],
                               length[i - 1][j - 1] + bit)
        counts[length[4][4]] += 1
    moment = sum(Fraction(count, 4**i) for i, count in enumerate(counts)) / 2**16
    assert counts == [1, 1007, 23824, 36608, 4096]
    assert moment == Fraction(9319, 2**18) and moment**5 < Fraction(1, 2**24)
    print(f"Verified {sum(counts):,} tiles. Chain counts {counts}, E[4^(-X)] = {moment}.")


def triangle_graph(size):
    """Map each oriented edge to its integer weight, by vertex class."""
    edges = [{}, {}, {}]
    for i, j in product(range(size), repeat=2):
        k = 2 * j - i
        if 0 <= k < size:
            triangle = ((i, j, i*i - 4*i*j + 2*j*j),
                        (j, k, 2*j*j - 4*j*k + k*k), (k, i, 2*k*i))
            for part, (a, b, weight) in enumerate(triangle):
                assert (a, b) not in edges[part]
                edges[part][a, b] = weight
    assert all(len(part) == (size*size + 1)//2 for part in edges)
    return edges


def check_nested_graphs():
    checked = 0
    for m, length in product(range(1, 7), repeat=2):
        coarse = triangle_graph(m)
        fine = triangle_graph(length)
        graph = [{((a, i), (b, j)): (w, v)
                  for (a, b), w in coarse[part].items()
                  for (i, j), v in fine[part].items()} for part in range(3)]
        for part in range(3):
            next_edges = graph[(part + 1) % 3]
            last_edges = graph[(part + 2) % 3]
            for (start, end), (w, v) in graph[part].items():
                surviving = 0
                for other in product(range(m), range(length)):
                    if (end, other) not in next_edges or (other, start) not in last_edges:
                        continue
                    w1, v1 = next_edges[end, other]
                    w2, v2 = last_edges[other, start]
                    vertices = [None] * 3
                    vertices[part], vertices[(part+1)%3], vertices[(part+2)%3] = start, end, other
                    (i, x), (j, y), (k, z) = vertices
                    assert w + w1 + w2 == (i - 2*j + k)**2
                    assert v + v1 + v2 == (x - 2*y + z)**2
                    surviving += int(w + w1 + w2 == v + v1 + v2 == 0)
                assert surviving == 1
                checked += 1
    print(f"Verified {checked:,} arrows in 36 two-level graphs.")


class Field:
    """Elements are numbered by the base-p digits of their coefficients."""

    def __init__(self, size):
        self.size = size
        self.p = {8: 2, 9: 3}.get(size, size)

    def add(self, a, b):
        if self.size == 8:
            return a ^ b
        if self.size == 9:
            return (a + b) % 3 + 3 * ((a//3 + b//3) % 3)
        return (a + b) % self.p

    def mul(self, a, b):
        if self.size == 8:  # F_2[T] modulo T^3 + T + 1
            result = 0
            for _ in range(3):
                if b & 1:
                    result ^= a
                a = (a << 1) ^ (0b1011 if a >= 4 else 0)
                b >>= 1
            return result
        if self.size == 9:  # F_3[T] modulo T^2 + 1
            x, y, z, w = a % 3, a//3, b % 3, b//3
            return (x*z - y*w) % 3 + 3*((x*w + y*z) % 3)
        return a*b % self.p

    def power(self, a, n):
        out = 1
        for _ in range(n):
            out = self.mul(out, a)
        return out

    def nonsingular(self, matrix):
        rows = [row[:] for row in matrix]
        for j in range(len(rows)):
            pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
            if pivot is None:
                return False
            rows[j], rows[pivot] = rows[pivot], rows[j]
            inverse = self.power(rows[j][j], self.size - 2)
            for i in range(j + 1, len(rows)):
                factor = self.mul(self.p - 1, self.mul(rows[i][j], inverse))
                rows[i] = [self.add(a, self.mul(factor, b))
                           for a, b in zip(rows[i], rows[j])]
        return True


def check_jacobians():
    counts = {}
    for size in (8, 9, 5, 11, 13, 17):
        field = Field(size)
        counts[size] = 0
        for alpha in range(1, size):
            if field.power(alpha, 6) == 1:
                continue
            beta = field.power(alpha, size - 2)
            assert field.mul(alpha, beta) == 1 and alpha != beta
            # For each allowed alpha, test both branch choices on the triangle.
            for x, y in ((alpha, beta), (beta, alpha)):
                jac = [[0] * 6 for _ in range(6)]
                for i in range(3):
                    # The two equations are x_(i+1) y_(i+2) = 1 and x_i + y_i = sigma.
                    jac[i][(i+1) % 3] = y
                    jac[i][3 + (i+2) % 3] = x
                    jac[3+i][i] = jac[3+i][3+i] = 1
                assert field.nonsingular(jac), (size, alpha, x, y)
                counts[size] += 1
    assert counts == {8: 12, 9: 12, 5: 4, 11: 16, 13: 12, 17: 28}
    by_field = ", ".join(f"F_{size} ({count})" for size, count in counts.items())
    print(f"Verified {sum(counts.values())} triangle Jacobians over {by_field}.")


if __name__ == "__main__":
    check_scaled_lu()
    check_tiles()
    check_nested_graphs()
    check_jacobians()
