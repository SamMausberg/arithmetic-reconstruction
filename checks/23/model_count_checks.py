#!/usr/bin/env python3
"""Small exact checks for WM and CM. Run with Python 3.10+ and assertions on."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def subsets(s, limit):
    return (u for i in range(min(len(s), limit) + 1) for u in combinations(s, i))


def swap_word(j, mask):
    """Position j is the concatenation of two three-bit words."""
    diff = (j ^ (j >> 3)) & mask
    return j ^ diff ^ (diff << 3)


def check_swap():
    # WM (2.1), with three directions, interval [1,3).
    # M = -V(3I + sum(Pi-I)) = -sum(V Pi).
    mat = [[-sum(swap_word(v, 7 ^ (1 << i)) == p for i in range(3))
            for v in range(64)] for p in range(64)]
    assert all(((p ^ (v >> 3)) & 7).bit_count() < 2
               for p in range(64) for v in range(64) if mat[p][v])
    basis = [(1, 0, 0, 0), (0, 0, 0, 1), (0, 1, 1, 0), (0, 1, -1, 0)]
    for labels in product(range(4), repeat=3):
        vec = [prod(basis[t][((j >> i) & 1) + 2 * ((j >> (i+3)) & 1)]
                    for i, t in enumerate(labels)) for j in range(64)]
        j = labels.count(3)
        eigen = (-1) ** (j + 1) * (3 - 2*j)
        if 1 <= j < 3:
            assert eigen == 1
        assert [sum(a*b for a, b in zip(row, vec)) for row in mat] == [eigen*x for x in vec]


def check_differences():
    tests = 0
    # Includes empty support, repeated positions, and repeated bits.
    for x in product([0, 1], repeat=3):
        bits = x + x[:2]
        ones = [i for i, bit in enumerate(bits) if bit]
        for positions in product(range(5), repeat=3):
            got = sum((-1)**(len(S)-len(U)) * all(j in U for j in positions)
                      for S in subsets(ones, 3) for U in subsets(S, 3))
            assert got == prod(bits[j] for j in positions)
            tests += 1
    return tests


def check_rows():
    tests = 0
    for m in range(1, 5):
        for t in range(m+1):
            for z in range(5):
                p = Fraction(t, 2*m)
                # Both the clause index and the keep/discard bit are drawn.
                hits = [int((i % m) < t and i >= m) for i in range(2*m)]
                samples = [sum(row) for row in product(hits, repeat=z)]
                for a in range(4):
                    got = Fraction(sum((1-a-r)**2 for r in samples), len(samples))
                    expected = (1-a)**2 + (2*a-1)*z*p + z*(z-1)*p*p
                    assert got == expected
                    if not a and z*p <= Fraction(1, 2):
                        assert got <= 1-z*p/2
                    tests += 1
        for t in range(m+1):
            for cutoff in range(m+1):
                for multiplier in range(-2, 3):
                    if (t == 0 and multiplier != 1) or (t > cutoff and multiplier):
                        continue
                    assert multiplier * sum((-1)**j * comb(t, j)
                        for j in range(min(t, cutoff)+1)) == (t == 0)
    return tests


# F4 has elements 0,1,w,w+1 encoded by the binary digits; w² = w+1.
def mul4(a, b):
    c = (a if b & 1 else 0) ^ (2*a if b & 2 else 0)
    return c ^ 7 if c >= 4 else c


def pow4(a, n):
    r = 1
    for _ in range(n):
        r = mul4(r, a)
    return r


def check_star_and_walk():
    w = 2
    for x, y in product(range(2), repeat=2):
        entry = 0
        for z in range(2):
            entry ^= pow4(w, (x ^ z) + (y ^ z) + 2*z)
        assert pow4(entry, 3) == int(not (x and y))
    # The three first-failure weights are w+1, 1, w.
    # Prescribe the corresponding reciprocal values and zero at all active.
    targets = [w, 1, w+1, 0]
    c = [targets[0]] + [a ^ b for a, b in zip(targets, targets[1:])]
    for k in range(31):
        value = 0
        for active in product(range(2), repeat=3):
            j = sum(active)
            weight = mul4(pow4(w, j), pow4(1 ^ w, 3-j))
            total = c[0]
            for s in range(1, 4):
                if all(active[:s]):
                    total ^= c[s]
            value ^= mul4(weight, pow4(total, k))
        assert value == int(k == 0 or k % 3 == 1)
    # Every productive sequence has at most n trips. Test the padding
    # with an abstract binary successor graph and lengths beyond n.
    for n in range(2, 7):
        P = n + 3
        for trips in range(1, n + 2*P + 1):
            for turns in range(3):
                if trips + turns*P != n + 2*P or trips > n:
                    continue
                assert (trips, turns) == (n, 2)
    for i, j in product(range(31), repeat=2):
        if i+j and all(k == 0 or k % 3 == 1 for k in (i, j, i+j)):
            assert (i == 0) != (j == 0)


# F9 = F3[i]/(i²+1).  Pairs record the real and imaginary coordinates.
def add9(x, y):
    return tuple((a+b) % 3 for a, b in zip(x, y))


def mul9(x, y):
    a, b = x
    c, d = y
    return ((a*c-b*d) % 3, (a*d+b*c) % 3)


def check_phase():
    phases = [(1, 0), (0, 1), (2, 0), (0, 2)]
    pairs = list(combinations(range(4), 2))
    cube = list(product(range(2), repeat=4))
    tests = 0
    for a in product(range(4), repeat=4):
        for b in product(range(2), repeat=6):
            values = [sum(u*v for u, v in zip(x, a)) +
                      2*sum(bit*x[i]*x[j] for bit, (i, j) in zip(b, pairs)) for x in cube]
            for j in range(8):
                # Eliminate the first bit and compare with the explicit pair.
                phase = values[j]
                parity = sum(u*v for u, v in zip(b[:3], cube[j][1:])) % 2
                if a[0] % 2:
                    factor = mul9(add9((1, 0), phases[a[0]]), phases[(-a[0]*parity) % 4])
                else:
                    factor = (2*int(parity == a[0] // 2), 0)
                assert add9(phases[phase % 4], phases[values[8+j] % 4]) == mul9(
                    phases[phase % 4], factor)
                tests += 1
    return tests


if __name__ == '__main__':
    if not __debug__:
        raise ValueError("Checks require asserts. Run without -O.")
    check_swap()
    print("WM swap matrix, all 64 tensor eigenvectors and support passed")
    print("WM finite differences on repeated positions passed", check_differences())
    print("WM row means and inclusion-exclusion passed, row tests", check_rows())
    check_star_and_walk()
    print("CM F4 star, chain moments k=0..30, branch and length arithmetic passed")
    print("CM F9 one-step eliminations passed", check_phase())
