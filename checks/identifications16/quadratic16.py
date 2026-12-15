"""Finite checks for How many quadratic cuts are needed? Python 3.10+."""
from fractions import Fraction
from itertools import product
from math import factorial


def bit(v, i):
    return v >> i & 1


def label_sum(x):
    s = 0
    while x:
        low = x & -x
        s ^= low.bit_length()
        x -= low
    return s


def powers(k):
    # Each displayed modulus is checked by the period below.
    modulus = [0, 3, 7, 11, 19, 37, 67, 131, 285][k]
    v, out = 1, []
    for _ in range(2**k-1):
        out.append(v)
        v <<= 1
        if v >= 2**k:
            v ^= modulus
    assert v == 1 and sorted(out) == list(range(1, 2**k))
    return out


def independent(rows):
    pivots = {}
    for row in rows:
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if not row:
            return False
        pivots[row.bit_length()] = row
    return True


def centres(a, K):
    for hi in range(2**(a-K)):
        for low in range(2**(K-1)):
            if not label_sum(low):
                for last in (0, 1):
                    yield (hi << K) + (last << (K-1)) + low


def points(k, a, K):
    seq = powers(k)
    for c in centres(a, K):
        labels = [c] + [c ^ (1 << i) for i in range(K-1)]
        for j in range(K * len(seq)):
            yield seq[j % len(seq)], labels[j % K], c


def cuts(k, a, K):
    S = []
    for x in points(k, a, K):
        S.append(x)
        if len(S) == k:
            yield S
            S = []
    if S:
        yield S


def make_lambdas(S, K):
    s = len(S)
    centre = [j for j, (_, u, c) in enumerate(S) if u == c]
    assert len(centre) <= 1
    final = centre[0] if centre else s-1
    selector = {bit(c, K-1): c for _, _, c in S}
    assert len(selector) == len(set(c for _, _, c in S))
    if len(selector) == 1:
        selector[1-next(iter(selector))] = S[0][2]
    positions = {}
    for j, (_, u, c) in enumerate(S):
        if j != final:
            flip = u ^ c
            assert flip.bit_count() == 1 and flip < 1 << (K-1)
            positions[j] = flip.bit_length()-1
    assert len(set(positions.values())) == len(positions)

    def lambdas(u):
        c = selector[bit(u, K-1)]
        vals = [0]*s
        for j, i in positions.items():
            vals[j] = (bit(u, i)-bit(c, i)) * (1-2*bit(S[j][2], i))
        vals[final] = 1-sum(vals)
        return vals

    for j, (_, u, _) in enumerate(S):
        assert lambdas(u) == [int(t == j) for t in range(s)]
    return lambdas


def evaluate(k, a, S, first, lambdas, b, u):
    if first:
        return (sum(bit(b, i) * (u ^ x[1]).bit_count()
                    for i, x in enumerate(S)) + b.bit_count()*(b.bit_count()-1)//2)
    vals = lambdas(u)
    out = sum(t*(t-1) for t in vals)
    for i in range(k+a):
        out += (bit(b + (u << k), i) -
                sum(t*bit(v + (s << k), i)
                    for (v, s, _), t in zip(S, vals)))**2
    return out


def degree(y):
    coeffs = y.copy()
    for i in range(len(y).bit_length()-1):
        for mask in range(len(y)):
            if bit(mask, i):
                coeffs[mask] -= coeffs[mask ^ (1 << i)]
    return max(m.bit_count() for m, x in enumerate(coeffs) if x)


def psd(weights, n, d):
    # Exact diagonal elimination on the matrix of the quadratic form.
    labels = [i for i in range(2**n) if i.bit_count() <= d]
    moments = [sum(w for x, w in enumerate(weights) if mask & x == mask)
               for mask in range(2**n)]
    M = [[Fraction(moments[i | j]) for j in labels] for i in labels]
    r = 0
    while M:
        a = M[0][0]
        if not a:
            assert not any(M[0])
            M = [row[1:] for row in M[1:]]
        else:
            assert a > 0
            M = [[x - row[0]*y/a for x, y in zip(row[1:], M[0][1:])]
                 for row in M[1:]]
            r += 1
    return r


def check(k, extra=0):
    K = 1 << (max(k, 2)-1).bit_length()
    a = K + extra
    n, d = k+a, k+a-1
    r = (2**k-1)*2**a
    denom = 1 + k*r*factorial(k)**2
    seen = set()
    count = crossings = 0
    if n <= 5:
        X = [int(x % (2**k) != 0) for x in range(2**n)]
        assert psd(X, n, d) == r and psd(X, n, d-1) == r-k
    for S in cuts(k, a, K):
        first = not count
        if first:
            assert [b for b, _, _ in S] == [1 << i for i in range(k)]
        count += 1
        crossings += len(set(c for _, _, c in S)) > 1
        assert independent(b for b, _, _ in S)
        tuples = {b + (u << k) for b, u, _ in S}
        assert tuples.isdisjoint(seen)
        seen.update(tuples)
        lambdas = make_lambdas(S, K)
        if n <= 8:
            Q = [evaluate(k, a, S, first, lambdas, b, u)
                 for u, b in product(range(2**a), range(2**k))]
            zeros = tuples | ({u << k for u in range(2**a)} if first else set())
            assert degree(Q) <= 2 and min(Q) == 0
            assert {x for x, v in enumerate(Q) if not v} == zeros
            if n <= 5:
                local = [w*(denom*t-1) for w, t in zip(X, Q)]
                psd(local, n, d-1)
    assert len(seen) == r and count == (r+k-1)//k
    print(f"k={k}, d={d}, rank={r}, groups={count}, boundary groups={crossings}")


if __name__ == "__main__":
    for k in range(1,9):
        check(k)
    check(1, 2)
    check(2, 1)
    check(3, 1)
    print("Exact localizing matrices verified for at most 5 bits.")
    print("All cut polynomials and zero sets verified for at most 8 bits.")
    print("All listed partitions, affine selectors and rank minors verified.")
