"""Check the rank equality and count recovery by direct finite calculations."""
from collections import Counter
from itertools import product


def rank(columns):
    basis = {}
    for x in columns:
        while x:
            i = x.bit_length() - 1
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def apply(matrix, vector):
    result = 0
    while vector:
        i = vector.bit_length() - 1
        result ^= matrix[i]
        vector ^= 1 << i
    return result


def monomials(n):
    # X is multiplication by x on two copies of F2[x]/x^n.
    # Enumerate every 2 by 2 matrix over that ring as the other operator Y.
    d = 2 * n
    mask = (1 << n) - 1

    def shift(v, j):
        return (((v & mask) << j) & mask) | ((((v >> n) << j) & mask) << n)

    count = free = 0
    for a, b in product(range(1 << d), repeat=2):
        y = [shift(z, j) for z in (a, b) for j in range(n)]
        if apply(y, a) or apply(y, b):
            continue
        count += 1
        r = rank([shift(v, n - 1) for v in y])
        # Y^2=0 and Y commutes with X. Count regular summands separately.
        assert r == int(rank(y + [1 << j for j in range(n)]) == d
                        or rank(y + [1 << j for j in range(n, d)]) == d)
        free += r
        for i in range(1, n):
            delta = n - i - rank([shift(v, i) for v in y])
            assert (delta == 0) == (r == 1)
            assert delta * (n - 1) >= (1 - r) * i
    print("Jordan blocks", (n, n), "square-zero partners", count, "free", free)


def ramified(n):
    # O = (Z/2^n)[w,t] with w^2 + w + 1 = 0 and t^2 = 2.
    # Entries are a + b*w + (c + d*w)*t.
    q = 2 ** n
    ring = list(product(range(q), repeat=4))
    zero = (0, 0, 0, 0)
    one = (1, 0, 0, 0)

    def add(x, y):
        return tuple((a + b) % q for a, b in zip(x, y))

    def bar(x):
        a, b, c, d = x
        return ((a - b) % q, -b % q, (c - d) % q, -d % q)

    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return ((a*e-b*f+2*(c*g-d*h)) % q,
                (a*f+b*e-b*f+2*(c*h+d*g-d*h)) % q,
                (a*g-b*h+c*e-d*f) % q,
                (a*h+b*g-b*h+c*f+d*e-d*f) % q)

    def reduce(x, m):
        return tuple(z % (2 ** ((m + 1 - i // 2) // 2)) for i, z in enumerate(x))

    def unitary(a, b, d):
        bb = mul(bar(b), b)
        return (add(mul(bar(a), a), bb) == one
                and add(mul(bar(d), d), bb) == one
                and add(mul(bar(a), b), mul(bar(b), d)) == zero)

    # At depth one take the four summands from the characteristic two
    # example. At depth two take the lines e1 and e1+2e2.
    if n == 1:
        matrices = [(a, b, add(a, b)) for a, b in product(ring, repeat=2)]
        smith = [0, 0, 1]
    else:
        matrices = [(a, zero, d) for a, d in product(ring, repeat=2)
                    if add(a, a) == add(d, d)]
        smith = [0, 1, 2]
    solutions = [row for row in matrices if unitary(*row)]
    reductions = []
    for m in range(1, 2*n + 1):
        residues = {tuple(reduce(x, m) for x in row) for row in solutions}
        if m > 1:
            fibres = Counter(tuple(reduce(x, m-1) for x in row) for row in residues)
            assert set(fibres.values()) == {2 ** sum(2 * a < m for a in smith)}
        reductions.append(len(residues))
    print("Doubled exponents", [2*a for a in smith], "unitary counts", reductions)


if __name__ == "__main__":
    monomials(3)
    monomials(4)
    ramified(1)
    ramified(2)
