"""Generate the two integer triples of the zero-sum example.

No dependencies. Matrices act on columns. Verify the literal multiplication
identities in Z[x,y]/(y^2 - x^3 + 2), including every basis vector.
Run "python3 elliptic.py --write" to generate elliptic.json.
Run "python3 elliptic.py" to compare an existing file with this calculation.
"""
from fractions import Fraction
import json
from pathlib import Path
import sys


def linear(*terms):
    result = {}
    for c, p in terms:
        for m, a in p.items():
            result[m] = result.get(m, 0) + c*a
    return {m: a for m, a in result.items() if a}


def mult(p, q):
    r = {}
    for (i, j), a in p.items():
        for (k, l), b in q.items():
            u, v = i+k, j+l
            factor = {(u+3, 0): 1, (u, 0): -2} if v == 2 else {(u, v): 1}
            r = linear((1, r), (a*b, factor))
    return r


one, x, y = [{m: 1} for m in [(0, 0), (1, 0), (0, 1)]]
a = linear((1, x), (-3, one))
b = linear((1, y), (-5, one))


def basis(d, pointed):
    if pointed:
        assert d in (4, 7)
        xa, xb = mult(x, a), mult(x, b)
        xxa, xxb = mult(x, xa), mult(x, xb)
        ps = [a, b, xa, xb, xxa, xxb, mult(x, xxa)][:d]
        assert all(sum(c*3**i*5**j for (i, j), c in p.items()) == 0 for p in ps)
    else:
        ms = [(i, j) for j in range(2) for i in range(d+1) if 2*i+3*j <= d]
        ps = [{m: 1} for m in sorted(ms, key=lambda z: 2*z[0]+3*z[1])]
    assert len(ps) == d
    return ps


def coordinates(v, ps):
    r = v
    z = []
    for p in reversed(ps):
        leading = max(p, key=lambda ij: 2*ij[0]+3*ij[1])
        assert p[leading] == 1
        c = r.get(leading, 0)
        z.append(c)
        r = linear((1, r), (-c, p))
    assert not r
    z.reverse()
    assert linear(*zip(z, ps)) == v
    return z


def triple(factors):
    matrices = []
    for letter in [one, x, y]:
        rows = [[0]*8 for _ in range(14)]
        u = v = 0
        for d, pointed in factors:
            source = basis(d, pointed)
            target = basis(d+3, pointed)
            for j, p in enumerate(source):
                z = coordinates(mult(letter, p), target)
                for i, c in enumerate(z):
                    rows[v+i][u+j] = c
            u += d
            v += d+3
        assert (u, v) == (8, 14)
        matrices.append(rows)
    return matrices


def rank(a):
    a = [[Fraction(x) for x in row] for row in a]
    r = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[pivot], a[r] = a[r], a[pivot]
        a[r] = [v/a[r][col] for v in a[r]]
        for i in range(r+1, len(a)):
            a[i] = [v-a[i][col]*w for v, w in zip(a[i], a[r])]
        r += 1
    return r


def main():
    data = {"curve": "y^2 = x^3 - 2", "point": [3, 5],
            "shape": [14, 8], "arrow_order": ["1", "x", "y"],
            "A": triple([(4, False), (4, True)]),
            "B": triple([(2, False), (6, False)])}
    for name in ("A", "B"):
        assert [rank(m) for m in data[name]] == [8, 8, 8]
    path = Path(__file__).with_name("elliptic.json")
    if sys.argv[1:] == ["--write"]:
        path.write_text(json.dumps(data, indent=1)+"\n", encoding="ascii")
    elif sys.argv[1:]:
        raise SystemExit("Use --write or no arguments")
    assert json.loads(path.read_text(encoding="ascii")) == data
    print("Verified all 48 multiplication columns in the integral coordinate ring.")
    print("All six matrices have shape 14 x 8 and rank 8 over Q.")
    print("The mathematical proof of the all-probe inequalities is in the paper and Lean.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O")
    main()

