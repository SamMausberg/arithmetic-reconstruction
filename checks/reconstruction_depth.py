"""Finite checks for N.2, P.4, Q.3, Q.4, R.3. Standard library only."""
from functools import cache
from itertools import combinations_with_replacement, product
from math import lcm
from pathlib import Path
from random import Random
import sys

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here / "03"))
from implications import demands, characteristic


def polynomial(p, weights):
    a = [1]
    for w in weights:
        b = [0] * (len(a) + (p-1)*w)
        for i, c in enumerate(a):
            for h in range(p):
                b[i+h*w] += c
        a = b
    return tuple(a)


def precision():
    count = 0
    for p, b in product((2, 3, 5), range(2, 6)):
        seen = {}
        for w in combinations_with_replacement(range(1, 9), b):
            c = polynomial(p, w)
            e = (sum(w)-b)//2
            z = tuple(sum(c[i+1:]) for i in range(e+1))
            key = (len(c), z)
            assert key not in seen, (w, seen.get(key))
            seen[key] = w
            count += 1
        for e, delta in product(range(1, 9), (0, 1)):
            a = polynomial(p, (1,)*(b-2)+(e, e+2+delta))
            b2 = polynomial(p, (1,)*(b-2)+(e+1, e+1+delta))
            assert a[:e] == b2[:e] and a[e] != b2[e] and len(a) == len(b2)
    print("N.2:", count, "weight lists and 192 sharpness pairs")


def powers():
    # Test the actual power equality by polynomial convolution over prime fields.
    total = 0
    for p in (2, 3, 5, 7):
        m = 3 if p == 2 else 2
        for d in range(2, 36):
            Q = d
            while True:
                try:
                    characteristic(Q)
                    break
                except ValueError:
                    Q -= 1
            free = [i for i in range(Q,d) if (i-1)%(p-1) == 0]
            last = 0
            for coeffs in product(range(p), repeat=len(free)):
                if not any(coeffs):
                    continue
                poly = {1: 1, **dict(zip(free, coeffs))}
                a = {0: 1}
                for _ in range(m):
                    b = {}
                    for i,x in a.items():
                        for j,y in poly.items():
                            b[i+j] = (b.get(i+j, 0) + x*y) % p
                    a = b
                for i,x in poly.items():
                    a[m*i] = (a.get(m*i, 0) - x) % p
                order = min(j for j,z in a.items() if z)
                assert order == min(i for i in free if poly[i]) + m - 1
                last = max(last, order + 1)
                total += 1
            assert last == (max(free)+m if free else 0)
    print("P.4:", total, "nonidentity nilpotent expansions, d through 35")


def mixed(q,d):
    # Independently minimize by covering coefficient rows and by partitioning degrees.
    p = characteristic(q)
    goal = frozenset((f,n) for f in range(1,d+1) for n in range(d//f))
    options = {}
    # Any g can be replaced by the lcm of the target degrees that divide it.
    possible = {1}
    for f in range(1,d+1):
        possible |= {lcm(g,f) for g in possible}
    for g,r in product(possible,range(1,d+1)):
        covered = (demands(q, ("M",g,r)) | demands(q, ("S",g,r))) & goal
        options[covered] = min(2*g*r, options.get(covered, 2*g*r))
    @cache
    def cover(rem):
        if not rem:
            return 0
        last = max(rem)
        return min(c + cover(rem-block) for block,c in options.items() if last in block)
    @cache
    def partition(mask):
        if not mask:
            return 0
        best = 10**10
        sub = mask
        while sub:
            if sub & (mask & -mask):
                block = [i+1 for i in range(d) if sub>>i & 1]
                r = max(d//f for f in block)
                b = r-1+int((r-1)%p == 0)
                best = min(best, 2*lcm(*block)*b + partition(mask-sub))
            sub = (sub-1)&mask
        return best
    assert cover(goal) == partition(2**d-1)
    return cover(goal)


def irreducibles(rows):
    rows = set(rows)
    return [a for a in rows if a != frozenset().union(*(b for b in rows if b < a))]


def single(q,D,extra):
    rows = [demands(q,(law,1,i)) for law in ("M","S","C")
            for i in range(1,D+1) if extra or law != "S" or i<D]
    nodes = irreducibles(rows)
    Random(1000*q+10*D+extra).shuffle(nodes)
    return [frozenset(i for i,b in enumerate(nodes) if b < a) for a in nodes]


def decode(lower,D,extra):
    atoms = {i for i,L in enumerate(lower) if not L}
    if D == 2:
        return (len(lower),2)
    if len(atoms) == 2:
        return (2,2)
    assert len(atoms) == 3
    counts = [len(L) for L in lower if atoms <= L]
    if not counts:
        return (D+int(len(lower)>2*D-2),D)
    p = min(counts)//2+1
    skipped = 2*D-2 + int(extra and D%p != 0) - len(lower)
    q = p
    while (D-2)//(q-1) > skipped:
        q *= p
    return (p,min(q,D))


def finite():
    total = 0
    for q in (2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,49,64,81,121):
        p = characteristic(q)
        for D,extra in product(range(2,35),(False,True)):
            lower = single(q,D,extra)
            assert decode(lower,D,extra) == (min(p,D+extra),min(q,D)), (q,D,extra)
            total += 1
    print("Q.4:",total,"anonymous orders with only degree one")


def compare():
    # Input pairs are maximal sum and product levels from direct ring arithmetic.
    lines = (here/"04"/"depths.txt").read_text().splitlines()
    for line in lines:
        q,D,*pairs = line.split()
        q,D = int(q),int(D)
        depths = [tuple(map(int,z.split(","))) for z in pairs]
        tests = {(j,n):frozenset(i for i,pair in enumerate(depths) if pair[j]<n)
                 for j in (0,1) for n in range(2,D+1)}
        J = irreducibles(tests.values())
        count = 2*D-2-((D-2)//(q-1) if q>2 else (D//2 if D>2 else 0))
        assert len(J) == count
        if q>2:
            assert len(J) == len(single(q,D,False))
        for n in range(2,D):
            succeeds = tests[0,n] <= tests[1,n+1]
            assert succeeds == (q%2==1 or n==2 or (n-2)%(2*(q-1))!=0)
    print("R.3:",len(lines),"orders from the stored computations in 04/depths.txt")


if __name__ == "__main__":
    precision()
    powers()
    for q in (2,3,5):
        print("Q.3: q =",q,"costs for d = 3 to 9:",[mixed(q,d) for d in range(3,10)])
    finite()
    compare()
