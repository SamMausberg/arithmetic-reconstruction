"""Match the paper's quadratic form against every entry of the Lean table.

Independent of check_monodromy.py. Recover the matrix by polarization,
then perform rational elimination. Integers only for the second bound.
"""
from itertools import combinations
from fractions import Fraction
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[2]
tex = (ROOT/"manuscript/chapters/monodromy21.tex").read_text()
terms = tex.split(r"\label{form}", 1)[1].split(r"\midrule", 1)[1].split(r"\end{array}", 1)[0]
terms = [(int(i), tuple(map(int, d)), int(w))
         for i, d, w in re.findall(r"(\d)\s*&\s*(\d{4})\s*&\s*(-?\d+)", terms)]
h = tuple(map(int, tex.split(r"h=(", 1)[1].split(")", 1)[0].split(",")))
assert len(terms) == 20 and len(h) == 10
assert r"1000\sum_{i,k}L_{ik}^2+2\sum_{(r,abcd,w)}w P(r,abcd)" in tex
T = list(combinations(range(10), 3))


def value(triples):
    p = {}
    for a, b, c in triples:
        for x, y, z in [(a,b,c), (b,c,a), (c,a,b)]:
            p[x,y,z] = 1
            p[x,z,y] = -1
    coeff = {}
    for (x,y,z), v in p.items():
        coeff[x,z] = coeff.get((x,z), 0) + v*h[(y-x)%10]
    total = 1000*sum(v*v for v in coeff.values())
    def P(i,j,k):
        return p.get((i%10,j%10,k%10), 0)
    for i in range(10):
        for r, offsets, w in terms:
            j = i+r
            a,b,c,d = (i+z for z in offsets)
            total += 2*w*(P(i,j,a)*P(b,c,d) - P(i,j,b)*P(a,c,d)
                           + P(i,j,c)*P(a,b,d) - P(i,j,d)*P(a,b,c))
    return total


def table(name):
    code = (ROOT/"lean/Arithmetic/Foundations/Completion/CirculantData21.lean").read_text()
    body = code.split("def "+name+" (k i t : Nat)", 1)[1].split("\ndef ", 1)[0]
    rows = [[int(k) for k in re.findall(r"-?\d+", r.split(" else")[0])]
            for r in body.split("entry t ")[1:]]
    assert len(rows) == 144 and all(len(r)==10 for r in rows)
    limits = [int(n) for n in re.findall(r"n.ble (\d+) then", body)]
    def check(start, length):
        if length > 1:
            split = length//2
            assert limits.pop(0)==start+split-1
            check(start, split)
            check(start+split, length-split)
    check(0, 144)
    assert not limits
    return [[rows[i//10*12 + j//10][(j-i)%10] for j in range(120)]
            for i in range(120)]


def rotate(t, r):
    return tuple(sorted((x+r)%10 for x in t))


def main():
    d = [value([t]) for t in T]
    a = [[x if i==j else 0 for j in range(120)] for i,x in enumerate(d)]
    for i,j in combinations(range(120), 2):
        pair = value([T[i],T[j]]) - d[i] - d[j]
        assert pair%2 == 0
        a[i][j] = a[j][i] = pair//2
    reps = [t for t in T if all(t <= rotate(t,r) for r in range(10))]
    perm = [T.index(rotate(t,r)) for t in reps for r in range(10)]
    assert sorted(perm)==list(range(120))
    assert [''.join(map(str,t)) for t in reps]==(
        '012 013 014 015 016 017 018 024 025 026 027 036'.split())
    m, u = table('M'), table('R')
    assert m == [[a[i][j] for j in perm] for i in perm]
    print("All 14400 Gram entries agree with the paper by polarization.")
    err = max(abs((1<<60)*m[i][j] - (1<<57)*(i==j) -
                  sum(r[i]*r[j] for r in u))
              for i in range(120) for j in range(120))
    print("Largest absolute error after subtracting the scaled identity:", err)
    assert err <= 2*10**12
    assert 9*((1<<57) - 120*2*10**12) >= 1<<60
    print("Certified lower bound 1/9.")
    det = Fraction(1)
    for i in range(120):
        v = a[i][i]
        assert v>0
        det *= v
        for j in range(i+1,120):
            t = Fraction(a[j][i], v)
            if t:
                for k in range(i+1,120):
                    a[j][k] -= t*a[i][k]
    assert str(det)==(ROOT/"checks/21/check_monodromy.txt").read_text().split(
        'Determinant: ', 1)[1].splitlines()[0]
    print("All 120 rational pivots positive. Determinant agrees with integer elimination.")


if __name__=="__main__":
    main()
