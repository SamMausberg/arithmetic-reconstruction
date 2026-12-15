"""Finite checks for The same group at every place. Python 3 standard library."""
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from random import Random


def rank2(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length() - 1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def binary_multiply(x, y, m=3, polynomial=0b1011):
    v = 0
    while y:
        if y & 1:
            v ^= x
        x <<= 1
        if x >> m:
            x ^= polynomial
        y >>= 1
    return v


def sq(x):
    return binary_multiply(x, x)


def involution(x):
    # In basis (1,w,w^2), T(w^2) = w^2 + 1.
    return x ^ (x >> 2)


def evaluate(x, y, switched):
    return sq(x) ^ binary_multiply(x, y) ^ (involution(sq(y)) if switched else sq(y))


def indices(mask):
    while mask:
        yield (mask & -mask).bit_length() - 1
        mask &= mask - 1


def apply(columns, v):
    total = 0
    for i in indices(v):
        total ^= columns[i]
    return total


def small_basis(switched):
    # Vectors use the polynomial basis of F_8. The first three free
    # coordinates encode a(x^2+xy) in basis (w^2,w^2+1,w).
    result = []
    offdiag = list(combinations(range(6), 2))
    for slot in range(18):
        rows = [0]*6
        mixed = 0
        u = 0
        if slot < 3:
            u = (4, 5, 2)[slot]
        else:
            i, j = offdiag[slot-3]
            rows[i] |= 1 << j
            rows[j] |= 1 << i
            if i < 3 <= j:
                mixed = binary_multiply(1 << i, 1 << (j-3))
        x_sq = u ^ mixed
        y_sq = involution(u) if switched else u
        diagonal = sq(sq(x_sq)) | (sq(sq(y_sq)) << 3)
        for i in indices(diagonal):
            rows[i] |= 1 << i
        result.append(tuple(rows))
    assert rank2(sum(x << (6*i) for i, x in enumerate(row)) for row in result) == 18
    return result


def small_actions(basis):
    # B_q is encoded as b_0 + l b_1 with l^2 = l + 1.
    actions = []
    for i in range(6):
        for layer in (18, 24):
            actions.append([(1 << j) ^ (basis[j][i] << layer) if j < 18 else 1 << j
                            for j in range(30)])
    actions.append([1 << j if j < 18 else 1 << (j+6) if j < 24 else (1 << (j-6)) ^ (1 << j)
                    for j in range(30)])
    return actions


def hom_dim(source, target):
    n = len(source[0])
    def equations():
        for a, b in zip(source, target):
            for i in range(n):
                support = [j for j in range(n) if b[j] >> i & 1]
                mask = sum(1 << (j*n) for j in support)
                for j in range(n):
                    yield (a[j] << (n*i)) ^ (mask << j)
    return n*n - rank2(equations())


def check_small():
    spaces = [small_basis(s) for s in (False, True)]
    actions = [small_actions(a) for a in spaces]
    swap = [2, 1] + [1 << i for i in range(2, 30)]
    for i in range(13):
        if 6 <= i < 12:
            assert [apply(swap, apply(actions[0][i], v)) for v in swap] == actions[1][i]
        else:
            assert actions[0][i] == actions[1][i]
    print("the 30-dimensional pair uses the single transposition (1,2)")
    hom = [[hom_dim(a,b) for b in actions] for a in actions]
    assert hom == [[1, 0], [0, 1]]
    print("Hom dimensions =", hom)
    planes = {tuple(sorted((u, v, u ^ v))) for u, v in combinations(range(1, 64), 2)}
    assert len(planes) == 651
    for switched, basis in enumerate(spaces):
        points = {(x,y) for x,y in product(range(8), repeat=2) if x+y and not evaluate(x,y, switched)}
        assert points == (set() if switched == 0 else {(4,2), (6,2), (2,4), (6,4)})
        for u,v,_ in planes:
            assert rank2(apply(a,u) | (apply(a,v) << 6) for a in basis) == 11
        one = set()
        rows = [0] * 6
        for step in range(1, 1 << 18):
            toggle = (step & -step).bit_length()-1
            rows = [x ^ y for x,y in zip(rows,basis[toggle])]
            if rank2(rows) == 1:
                z = next(x for x in rows if x)
                one.add((z & 7, z >> 3))
        assert one == points
        print("switch", switched, "all 651 two-row tests and 2^18 forms, rank-one points =", sorted(one))


def check_code():
    # Smaller constants than the paper's convenient uniform bound.
    # The proof needs 2*(x+2) <= t and m - 2*t - x > max(x,k).
    # Here x=5, m=64, t=16, a=k=s=1, no required equations.
    m, t = 64, 16
    poly = (1 << m) | 0b11011
    def mul(x,y):
        return binary_multiply(x,y,m,poly)
    powers = []
    for i in range(m):
        row = [1 << i]
        for j in range(m):
            row.append(mul(row[-1], row[-1]))
        assert row[m] == row[0]
        powers.append(row)
    # x^(2^64) = x, gcd(x^(2^32)-x,poly)=1 certify irreducibility.
    f,g = poly,powers[1][32]^2
    while g:
        while f.bit_length() >= g.bit_length():
            f ^= g << (f.bit_length()-g.bit_length())
        f,g = g,f
    assert f == 1
    # In coordinates dual for the trace pairing, each linear functional
    # on the parameters is the concatenation of its field coefficients.
    coeffs = {}
    for i,j in combinations_with_replacement(range(m), 2):
        v = mul(1 << i, 1 << j)
        for k in range(1,t+1):
            v |= (mul(1 << i,powers[j][k]) ^ mul(1 << j,powers[i][k])) << (m*k)
        coeffs[i,j] = coeffs[j,i] = v
    assert rank2(coeffs.values()) == m*(t+1)
    rng = Random(161)
    for _ in range(20):
        u, v = rng.sample(range(1,1 << (m-5)), 2)
        vectors = [1 << i for i in range(5)] + [u << 5, v << 5]
        projections = [apply([coeffs[i,j] for i in range(m)],z) for z in vectors for j in range(m)]
        assert rank2(projections) == 7*m-21
    for _ in range(100):
        coeff = rng.randrange(1,1 << (m*(t+1)))
        rows = [sum(((coeffs[i,j] & coeff).bit_count() & 1) << j for j in range(m))
                for i in range(m)]
        assert rank2(rows) >= m-2*t
    # The two small unpadded blocks are diag(x,(y-x)I_2,e*y*I_2).
    # Optional constraint x=0 removes the unique rank-one line.
    for e in (0,1):
        count = sum(x + 2*(x^y) + 2*e*y == 1 for x,y in product(range(2),repeat=2))
        assert count == 1-e
    print("binary trace code, m = 64, t = 16, dimension = 1088, 20 row spaces, 100 ranks passed")


if __name__ == "__main__":
    check_small()
    check_code()
