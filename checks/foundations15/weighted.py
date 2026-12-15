"""Exact comparisons for the three-failure and four-query formulas.

Only the Python standard library is needed. All Walsh norms have
integer scale. No optimizer or floating point tolerances are used.
"""
from itertools import combinations, combinations_with_replacement
from random import Random


def signs(m):
    return [-1 if m >> i & 1 else 1 for i in range(8)]


def norm(v):
    a, b, c, d, e, f, g, h = v
    a, b, c, d, e, f, g, h = a+b, a-b, c+d, c-d, e+f, e-f, g+h, g-h
    a, b, c, d, e, f, g, h = a+c, b+d, a-c, b-d, e+g, f+h, e-g, f-h
    return sum(map(abs, (a+e,b+f,c+g,d+h,a-e,b-f,c-g,d-h)))


def units():
    rand = Random(7851)
    weights = [[1]*8, [0]+[1]*7, [0]*7+[1], [0]*5+[4,6,7]]
    weights += [[rand.randrange(32) for _ in range(8)] for _ in range(24)]
    for mu in weights:
        # k = 3. Enumerate all signs with the required parity, before
        # taking the norm. A 4-point even dual can give less than the
        # best pair, so include the pair option on both sides.
        p = 8*sum(sorted(mu)[-2:])
        for parity in (0, 1):
            vals = [norm([s*w for s, w in zip(signs(m), mu)])
                    for m in range(256) if m.bit_count() % 2 == parity]
            assert max(p, max(vals)) == max(
                p, 2*(sum(mu)+2*max(mu)-2*(1-parity)*min(mu)))
    print("Graph formula:", 2*len(weights), "weighted parity classes checked.")


def all_flats():
    # No use of the projection or dual sign classification here.
    # Enumerate every affine 3-flat in the full 6-dimensional frequency
    # space. Remove duplicates by sorting the underlying set.
    flats = set()
    for a,b,c in combinations(range(1,64),3):
        if a^b == c:
            continue
        U = (0,a,b,a^b,c,c^a,c^b,c^a^b)
        if tuple(sorted(U)) in flats:
            continue
        for t in range(64):
            flats.add(tuple(sorted(t ^ v for v in U)))
    # Lexicographic order is an affine parametrization by elimination.
    assert len(flats) == 11160
    for mu in ([1]*8, [0]+[1]*7, [1,3,8,15,10,3,5,7], [5,6,6,8,6,6,7,6]):
        for h in (0, 1, 5, 137, 251):
            f = [mu[i&7]*(-1)**(((i>>3)&i).bit_count()+((h>>(i&7))&1))
                 for i in range(64)]
            actual = max(norm(f[v] for v in F) for F in flats)
            formula = max(8*sum(sorted(mu)[-2:]),
                          2*(sum(mu)+2*max(mu)-2*(1-h.bit_count()%2)*min(mu)))
            assert actual == formula
    print("All 11160 affine 3-flats in six bits checked for 20 weighted sign laws.")


def incidence():
    # Exhaust every function on four bits. An odd restriction has a
    # unique centre. A nonzero cubic with even support gives eight pairs.
    hyper = []
    for mask in range(1,16):
        H = sum(1 << x for x in range(16) if (mask & x).bit_count()%2)
        hyper += [H, 65535 ^ H]
    counts = {0:0,15:0,16:0}
    for h in range(65536):
        odd = [H for H in hyper if (h&H).bit_count()%2]
        counts[len(odd)] += 1
        inc = [sum(H >> x & 1 for H in odd) for x in range(16)]
        if len(odd) == 15:
            assert sorted(inc) == [7]*15+[15]
            z = inc.index(15)
            assert not any(((h^(1<<z))&H).bit_count()%2 for H in hyper)
            # Taking integer weight one on the other points gives the
            # exact upper bound, matching the incidence lower bound.
            assert all((H & (65535^(1<<z))).bit_count()==7 for H in odd)
        else:
            assert set(inc) == {len(odd)//2}
    print("Odd hyperplanes on four bits (number: functions):", counts)


def thresholds():
    # Enumerate ranks, without presupposing the balanced extremizer.
    # For x = 33/32 all tests compare exact integers.
    def numerator(t):
        return 33**t-32**t

    cases = 0
    for n in range(2,41):
        base,extra = divmod(n+1,3)
        prod = numerator(base)**(3-extra)*numerator(base+1)**extra
        for a,b,c in combinations_with_replacement(range(1,n+1),3):
            for d in range(max(a+b+c-n,1),a+1):
                # (x^a-1)(x^b-1)(x^c-1)/(x^d-1)
                # <= balanced product / (x-1).
                left = numerator(a)*numerator(b)*numerator(c)*32**(n+d-a-b-c)
                assert left <= prod*numerator(d)
                cases += 1
    print("Three failures:", cases, "rank and loss patterns at x = 33/32.")


if __name__ == "__main__":
    units()
    all_flats()
    incidence()
    thresholds()
