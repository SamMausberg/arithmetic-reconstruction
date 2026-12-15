"""Exact, standalone integer verification of the two forms in dimension five."""

from collections import Counter
from itertools import permutations, product

I = range(5)
P = (1, 0, 3, 2, 4)
S = (0, 1, 2, 4, 3)
T = (0, 2, 1, 4, 3)


def sign(word):
    if len(set(word)) < 5:
        return 0
    return (-1)**sum(x > y for i, x in enumerate(word) for y in word[i+1:])


def complete(word, slot):
    """Return the nonzero coefficients for a single projector row."""
    for j in I:
        z = sign(word[:slot] + (j,) + word[slot+1:])
        if z:
            yield word[slot], j, z


def form(Q, s, t):
    """Build the coefficients of A_ij B_kl directly from the determinant."""
    out = Counter()
    terms = 0
    for h in permutations(I):
        if any(h[i] == P[i] or h[i] == Q[i] for i in I):
            continue
        pairs = [tuple(permutations(sorted(set(I) - {P[i], Q[i], h[i]}))) for i in I]
        for w in product(*pairs):
            x, y = zip(*w)
            c = sign(h)
            for i in I:
                c *= sign((P[i], Q[i], x[i], y[i], h[i]))
            for i, j, a in complete(x, s):
                for k, l, b in complete(y, t):
                    out[i, j, k, l] += c * a * b
                    terms += 1
    return terms, {key: c for key, c in out.items() if c}


# Each item has a signed weight, the form, and the permutation of coordinates
# applied to a coefficient array. For instance 4S01234 denotes four times S.
OFF = """
4S01234 -5S01243 3S01423 4S02134 -2S02143 -8S02314
7S02341 -4S02413 1S02431 -3S04123 -3S04213 3S04231
-8S20134 7S20143 4S20314 -2S20341 -3S20413 4S23014
-5S23041 3S23401 4S24013 3T01234 1T01324 -1T02134
-5T02314 4T02341 -1T03124 -1T03214 -2T10234
"""
DIAG = """
2S01234 -5S01243 7S01423 1S02134 5S02143 -3S02314
-3S02413 -4S02431 4S04123 1S04213 -1S04231 -3S20134
1S20314 5S20341 -7S20413 2S23014 -5S23041 7S23401
4S24013 -2S40123 -2S40213 2S40231 4S42013 3T01234
3T01324 6T01342 -3T02134 -6T02314 -3T02341 6T03124
3T03142 3T03214
"""


def combine(cert, forms):
    out = Counter()
    for item in cert.split():
        w, name, p = int(item[:-6]), item[-6], item[-5:]
        assert sorted(p) == list("01234")
        inv = [p.index(str(i)) for i in I]
        for key, z in forms[name].items():
            out[tuple(inv[i] for i in key)] += w*z
    return {key: c for key, c in out.items() if c}


def main():
    ns, split = form(S, 0, 2)
    nt, cycle = form(T, 2, 3)
    assert (ns, nt) == (68, 70)
    forms = {"S": split, "T": cycle}
    assert combine(OFF, forms) == {(0, 1, 1, 0): 32}
    assert combine(DIAG, forms) == {
        (i, i, j, j): 32 if i == j else -32 for i in (0, 1) for j in (0, 1)
    }
    assert {key for key, c in split.items() if c % 2} == {
        key for i in (2, 3) for j in (0, 1) for key in ((i, i, j, j), (i, j, j, i))
    }
    print("Verified 68 split and 70 cyclic terms")
    print("Verified both integer identities and the characteristic-two rectangle")


if __name__ == "__main__":
    main()
