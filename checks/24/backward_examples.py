"""Small exact checks for Parts VIII and IX. Run with Python 3.10 or later."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


def vectors(n, p=2):
    return product(range(p), repeat=n)


def dot(a, b, p=2):
    return sum(x * y for x, y in zip(a, b)) % p


def image(M, v, p=2):
    return tuple(dot(r, v, p) for r in M)


def matching_drop():
    """Compare the two kernels and the inverse test for full drop over F2."""
    count = 0
    for n in range(1, 4):
        V = list(vectors(n))
        for M in product(V, repeat=n):
            inv = {image(M, x): x for x in V}
            if len(inv) < len(V):
                continue
            for s in range(1, n + 1):
                for I in combinations(range(n), s):
                    for J in permutations(range(n), s):
                        K = [inv[tuple(int(i == h) for h in range(n))] for i in I]
                        diagonal = all(i == j or not K[i][J[j]]
                                       for i in range(s) for j in range(s))
                        for D in vectors(s):
                            def rhs(x):
                                return tuple(d * x[j] for d, j in zip(D, J))

                            def embed(z):
                                return tuple(z[I.index(i)] if i in I else 0 for i in range(n))

                            fixed = {inv[embed(z)] for z in vectors(s) if z == rhs(inv[embed(z)])}
                            kernel = {x for x in V if image(M, x) == embed(rhs(x))}
                            assert fixed == kernel
                            assert (len(fixed) == 2**s) == (
                                diagonal and all(D) and all(K[j][J[j]] for j in range(s)))
                            count += 1
    print(f'RB   {count} matrices with specified matchings and binary changes, orders 1 through 3')


def walk():
    """Use direct bilinear character counts for B. Check the two stability bounds."""
    count = hits = 0
    for n, p in [(2, 2), (3, 2), (2, 3)]:
        V = list(vectors(n, p))
        U = [x for x in V if sum(bool(i) for i in x) == 1]
        zero = (0,) * n
        Ms = list(product(V, repeat=n))
        for t in (1, 2):
            diff = Counter([zero])
            for _ in range(2*t):
                new = Counter()
                for u, x in product(U, diff):
                    new[tuple((a+b) % p for a, b in zip(x, u))] += diff[x]
                diff = new
            den = sum(diff.values())
            p0 = Fraction(diff[zero], den)
            beta = {x: 1 - Fraction(p * sum(bool(c) for c in x), (p-1)*n) for x in V}
            # Average over all nontrivial additive characters. The walk is scalar invariant.
            B = {}
            for M in Ms:
                zeros = sum(diff[x] * diff[y] for y in diff for x in diff
                            if not dot(x, image(M, y, p), p))
                B[M] = Fraction(p * zeros - den**2, (p-1) * den**2)
            for L in Ms:
                spaces = [{image(A, x, p) for x in V} for A in [L, tuple(zip(*L))]]
                qr = len(spaces[0])
                excess = max(sum(beta[v]**(2*t) for v in C if v != zero) for C in spaces)
                for E in Ms:
                    M = tuple(tuple((a+b) % p for a, b in zip(l, e)) for l, e in zip(L, E))
                    weight = sum(bool(x) for e in E for x in e)
                    a = 1 - Fraction(p * weight, (p-1)*n*n)
                    assert qr * B[M] >= B[E] >= a**(4*t*t)
                    assert qr * B[M] - a**(4*t*t) >= p0 * ((1-a**(2*t))**2 + excess)
                    equal = qr * B[M] == a**(4*t*t)
                    assert equal == ((weight == 0 or p == 2 and weight == n*n) and excess == 0)
                    count += 1
                    hits += equal
    print(f'RI   {count} decompositions and walk lengths over F2 and F3, {hits} equalities')


def sparsity():
    """Check every nonzero coefficient, including over odd characteristic."""
    count = hits = 0
    for p in (2, 3):
        masks = range(8)
        for c in vectors(len(masks), p):
            S = [i for i in masks if c[i]]
            w = sum(sum(c[i] for i in S if i & x == i) % p != 0 for x in masks)
            for i in S:
                s = sum(i & j == i for j in S)
                assert w >= 2**(3-i.bit_count()-(s.bit_length()-1))
                equal = w * len(S) == 2**(3-i.bit_count())
                assert w * len(S) >= 2**(3-i.bit_count())
                J = 0
                for j in S:
                    J |= j & ~i
                expected = {i | j: c[i] * (-1)**j.bit_count() % p for j in masks if J & j == j}
                assert equal == ({j: c[j] for j in S} == expected)
                count += 1
                hits += equal
    print(f'SP   {count} marked terms on three bits over F2 and F3, {hits} equalities')


def answers():
    """Check absence of nonzero zeros at infinity for N=3, d=2 over F3 and F5."""
    count = 0
    for p in (3, 5):
        for a, b, c, d in vectors(4, p):
            # W uses a+bi at i=0,1,2 and constants c,d on adjacent diagonals.
            x, y, z = (a+b*i for i in range(3))
            F = [x*y-c*d, (x+y)*z-c*d, c*c, d*d]
            assert any(t % p for t in F) == any((a, b, c, d))
            count += 1
    print(f'ML   {count} homogeneous tests at infinity, N=3 and d=2 over F3 and F5')


def quadratics():
    count = 0
    for p in (2, 3, 5, 7):
        for a, b in vectors(2, p):
            solutions = [(x, y, u, v) for x, y, u, v in vectors(4, p)
                         if (x*u-a) % p == (v*y-b) % p == (x+v-1) % p == (u+y-1) % p == 0]
            predicted = [((1+a-b-u) % p, (1-u) % p, u, (u-a+b) % p) for u in range(p)
                         if (u*u-(1+a-b)*u+a) % p == 0]
            assert sorted(solutions) == sorted(predicted)
            count += 1
    print(f'CR   {count} pairs of cycle parameters over F2, F3, F5 and F7')


def prefixes():
    """Recover a Boolean fibre from a product by the order of its first coefficient."""
    m = 3
    words = list(vectors(m))
    count = 0
    # A Galois extension variable is unnecessary. Keep polynomials in u, x, v.
    for p in (2, 3):
        for answers in vectors(len(words)):
            accepted = {w for w, value in zip(words, answers) if value}

            def order(prefix):
                H = {(0, 0, 0): 1}
                for w, value in zip(words, answers):
                    factor = {(0, 0, 0): 1-value, (1, 0, 1): 1}
                    factor.update({(1, i+1, 0): a-b for i, (a, b) in enumerate(zip(prefix, w))})
                    nxt = Counter()
                    for (u, x, v), coeff in H.items():
                        for (du, dx, dv), c in factor.items():
                            if c:
                                nxt[u+du, x+dx, v+dv] += coeff * c
                    H = {e: c % p for e, c in nxt.items() if c % p}
                a = min(u for u, x, v in H)
                assert a == len(accepted)
                return min(v for u, x, v in H if u == a)

            tree = [()] if order(()) else []
            for _ in range(m):
                tree = [pref + (b,) for pref in tree for b in range(2) if order(pref + (b,))]
            assert set(tree) == accepted
            count += 1
    print(f'CR   {count} three-bit sets recovered by prefix orders over F2 and F3')


def openings():
    """Take a generator with repeated seeds and explicit collisions."""
    n = 2
    G = [0, 0, 17, 19]
    count = total_failure = 0
    for mask in range(1 << (4*n-1)):
        shift = list(range(4))
        for b in range(4):
            shift[b] = b
            for i in range(n):
                if b >> i & 1:
                    shift[b] ^= ((mask >> (n-1-i)) & ((1 << (3*n))-1)) << n

        def pi(y):
            return y ^ shift[y % 4]

        actual = Counter()
        ambiguous = False
        for y in range(1 << (4*n)):
            direct = [(s, b) for s in range(4) for b in range(4) if y == G[s] ^ shift[b]]
            via_pi = [(s, (y ^ G[s]) % 4) for s in range(4) if pi(y) == pi(G[s])]
            assert direct == via_pi
            actual[y] = len(direct)
            ambiguous |= len({b for s, b in direct}) > 1
            for s, b in direct:
                k = sum(pi(v) == pi(G[s]) and v != G[s] for v in G)
                a = G.count(G[s])
                assert sum(c == b for r, c in direct) == a
                assert a + k == len(direct)
                assert a + k <= a * (1 << k)
            count += 1
        assert sum(bool(z) for z in actual.values()) == 4 * len({pi(v) for v in G})
        total_failure += ambiguous
    assert total_failure * 2**(3*n) <= 6 * 2**(4*n-1)
    print(f'OW   {count} public strings for a repeated generator image, {total_failure} bad Toeplitz choices')


def signs():
    """F4 with the polynomial t^2+t+1. Compare each block to the all-ones first half."""
    def mul(x, y):
        z = (x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
        return z ^ 7 if z & 4 else z

    peak = 0
    for a, d, u, v in vectors(4, 4):
        if a or d or u or v:
            total = sum((-1)**((mul(mul(a, x) ^ mul(d, mul(x, x)) ^ v, y) ^ mul(u, x)) & 1)
                        for x, y in vectors(2, 4))
            peak = max(peak, abs(total))
    assert peak == 8
    print('TC   255 nonzero differences over F4, peak normalized inner product 1/2')


def power():
    def predicted(n, p):
        if not any(n):
            return 1
        q = 1
        while q * p <= max(n):
            q *= p
        high = sum(k // q for k in n)
        if high >= p:
            return p*q
        return q*high + predicted([k % q for k in n], p)

    count = 0
    for p in (2, 3, 5, 7):
        for n in vectors(3, 7):
            # Multiply by x+y+z repeatedly in the quotient.
            powers = {(0, 0, 0): 1}
            e = 0
            while powers:
                nxt = Counter()
                for w, coef in powers.items():
                    for i in range(3):
                        if w[i] < n[i]:
                            nxt[w[:i] + (w[i]+1,) + w[i+1:]] += coef
                powers = {w: a % p for w, a in nxt.items() if a % p}
                e += 1
            assert e == predicted(n, p)
            count += 1
    print(f'TP   {count} triples of powers at most seven over F2, F3, F5 and F7')


if __name__ == '__main__':
    matching_drop()
    walk()
    sparsity()
    answers()
    quadratics()
    prefixes()
    openings()
    signs()
    power()
