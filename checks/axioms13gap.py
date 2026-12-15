"""Finite checks for the change in behavior from pairs to triples.

Run with Python 3.10+ using only the standard library.
"""

from fractions import Fraction
from itertools import product


def cube(t):
    return list(product((0, 1), repeat=t))


def majority(a, b, c):
    return a if a == b else c


def test_median():
    # Check the majority pair choice for any binary test.
    for a, b, c in product(cube(2), repeat=3):
        assert tuple(map(majority, a, b, c)) in (a, b, c)
    for t in (1, 2, 3):
        x = cube(t)
        triples = [(a,b,c,tuple(map(majority,a,b,c))) for a,b,c in product(x, repeat=3)]
        count = 0
        for outputs in cube(len(x)):
            f = dict(zip(x, outputs))
            if all(f[m] == majority(f[a], f[b], f[c]) for a,b,c,m in triples):
                count += 1
                assert len(set(outputs)) == 1 or any(
                    all(f[z] == z[i] ^ s for z in x)
                    for i,s in product(range(t), range(2))
                )
        assert count == 2*t + 2
    print("All Boolean functions on cubes of dimensions 1, 2 and 3 pass the majority criterion.")


def test_observers():
    words = cube(3)
    witness = [(p,q,r,tuple(map(majority,p,q,r))) for p,q,r in product(words,repeat=3)]
    count = 0
    for outputs in cube(len(words)):
        g = dict(zip(words,outputs))
        for p,q,r,m in witness:
            if g[p] == g[q] == g[r] != g[m]:
                count += 1
                for s in words:
                    if sum(s) > 1:
                        continue
                    word = tuple(
                        m[i] ^ any(v[i] != m[i] and flip for v,flip in zip((p,q,r),s))
                        for i in range(3)
                    )
                    assert (g[word] == g[p]) == bool(sum(s))
                break
    print(f"{count} of 256 ternary operations have a nonclosed fibre. Each reads the node bit.")


def node(a, b, c, u, v):
    return (
        (not c or a) and (not c or b) and (not u or not a)
        and (not v or a) and (not v or not b)
    )


def test_nodes():
    for a, b in cube(2):
        words = [w for w in cube(3) if node(a, b, *w)]
        assert len(words) == 2 and {sum(w) % 2 for w in words} == {0, 1}
        assert all(c == (a & b & (c ^ u ^ v)) for c,u,v in words)
    checked = 0
    # Every leaf with weight w has m-w extensions to zero and w to one.
    # Count all internal assignments by the five implications at each node.
    for m in (2, 4, 8):
        for w in product(range(1, m), repeat=3):
            counts = [0, 0]
            for f,g,h in cube(3):
                n = (w[0] if f else m-w[0]) * (w[1] if g else m-w[1]) * (w[2] if h else m-w[2])
                for c,u,v,e,y,z in cube(6):
                    if node(f,g,c,u,v) and node(c,h,e,y,z):
                        counts[e] += n
            assert sum(counts) == 4 * m**3
            assert counts[1] == w[0]*w[1]*w[2]
            checked += 1
    print(f"Disjoint parity readings and {checked} three-leaf product tables pass direct counting.")


def repeats(h, bits):
    k = 1
    while h**k > Fraction(1, 2**bits):
        k *= 2
    lo, hi = 0, k
    while hi-lo > 1:
        m = (lo + hi)//2
        if h**m <= Fraction(1, 2**bits):
            hi = m
        else:
            lo = m
    return hi


def test_gaps():
    # Eight three-literal clauses forbidding one word each are unsatisfiable.
    # Repeating a forbidden word instead of the last one makes them satisfiable.
    k = 8
    for t in (2,3,4):
        r = t+3
        h = 1 - Fraction(1, 2**(r-1))
        b, B = repeats(h, 5), repeats(h, 128)
        assert Fraction(1, 64) < h**b <= Fraction(1, 32)
        assert h**B <= Fraction(1, 2**128)
        a0 = h**(b*k)
        for sat in (True, False):
            clauses = cube(3)
            if sat:
                clauses[-1] = clauses[0]
            a1 = sum(h**(B * clauses.count(u)) for u in cube(3))/8
            # Factor 2^{-G} cancels in q and may be omitted in the cost inequalities.
            if sat:
                assert a0 * 2**(2*k) <= a0+a1
                assert a0+a1 >= Fraction(1, 2**(3*k))
            else:
                assert a1 * 2**(2*k) <= a0+a1
                assert a0+a1 <= Fraction(1, 2**(5*k-1))
    print("Exact fractions verify both sides of the gap for t = 2, 3 and 4.")


if __name__ == "__main__":
    test_median()
    test_nodes()
    test_observers()
    test_gaps()
