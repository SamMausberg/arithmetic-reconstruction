"""Check the finite normal determinant identities in dimensions 4, 5, 6 and 7.

This is a second implementation of the short coefficient checks. It uses
only Python's standard library and reads the ASCII file six.txt. The Lean
proofs do not import this code or rely on any output of this program.
"""
from collections import Counter
from itertools import permutations, product
from math import prod
from pathlib import Path

import field4_certificate as four
import field5_short as five


def sign(w):
    if len(set(w)) != len(w):
        return 0
    return (-1) ** sum(x > y for i, x in enumerate(w) for y in w[i+1:])


def terms(design):
    """Choose the tested, X, and Y coordinates in each omitted triple."""
    n = len(design)
    assert all(len(set(d)) == 3 and tuple(sorted(d)) == d for d in design)
    assert sorted(i for d in design for i in d) == sorted(list(range(n))*3)
    for z in permutations(range(n)):
        if any(i not in d for i, d in zip(z, design)):
            continue
        for xy in product(*(permutations(set(d)-{i}) for d, i in zip(design, z))):
            x, y = zip(*xy)
            yield x, y, sign(z) * prod(map(sign, zip(x, y, z)))


def marked(w, s):
    """A marked slot gives at most one surviving projector entry."""
    missing = set(range(len(w))) - set(w[:s] + w[s+1:])
    if len(missing) == 1:
        j, = missing
        yield w[s], j, sign(w[:s] + (j,) + w[s+1:])


def active(c):
    return {k: v for k, v in c.items() if v != 0}


def six():
    d = ((0, 1, 3), (1, 2, 5), (2, 4, 5), (2, 3, 4), (0, 3, 4), (0, 1, 5))
    atoms, full = Counter(), Counter()
    total = hits = 0
    for x, y, c in terms(d):
        total += 1
        for i, j, t in marked(y, 0):
            hits += 1
            atoms[x, i, j] += c*t
            full[i, j] += c*t*sign(x)
    assert (total, hits) == (1280, 256)
    assert active(full) == {(i, i): 16 for i in d[0]}
    core = [t for t, n in atoms.items() if n % 2]
    assert len(core) == 76
    parity = set()
    order = list(range(6))
    jobs = Path(__file__).with_name("six.txt").read_text(encoding="ascii").splitlines()
    assert len(jobs) == 2428
    for job in jobs:
        p, r = [tuple(map(int, w)) for w in job.split()]
        assert sorted(p) == sorted(r) == order
        for x, i, j in core:
            g = frozenset(tuple(sorted((r[a], r[b]))) for a, b in zip(x, p))
            if len(g) == 6:
                parity.symmetric_difference_update([(g, r[i], r[j])])
    square = frozenset((i, i) for i in order)
    target = set()
    for i, j in ((0, 1), (1, 2)):
        delta = square - {(i, i)} | {(i, j)}
        target.update([(square, i, i), (delta, i, j)])
    assert parity == target
    print("Dimension 6 verified. 1,280 terms, 76 parity terms, 2,428 jobs, 4 survivors.")


def seven_form(d, s, t, size):
    c = Counter()
    hits = 0
    for x, y, k in terms(d):
        for i, j, a in marked(x, s):
            for l, m, b in marked(y, t):
                c[i, j, l, m] += a*b*k
                hits += 1
    assert hits == size
    return active(c)


def seven():
    def D(*rows):
        return tuple(tuple(map(int, d)) for d in rows)
    s = seven_form(D("234", "345", "014", "013", "026", "256", "156"), 0, 2, 172)
    t = seven_form(D("345", "134", "024", "013", "026", "256", "156"), 2, 3, 174)
    u = seven_form(D("345", "134", "024", "013", "126", "256", "056"), 2, 3, 174)
    sw = (1, 0, 2, 3, 4, 5, 6)
    a = Counter(s)
    a.update({tuple(sw[i] for i in k): v for k, v in s.items()})
    b = Counter(u)
    b.subtract(t)
    assert active(a) == {k: -2*v for k, v in five.form(five.S, 0, 2)[1].items()}
    assert active(b) == {k: 2*v for k, v in five.form(five.T, 2, 3)[1].items()}
    print("Dimension 7 verified. Three marked forms give both dimension 5 identities.")


def word_check():
    def is_cycle(a):
        x = 0
        for i in range(1, len(a)+1):
            x = a[x]
            if x == 0:
                return i == len(a)
        return False

    for n in (5, 7):
        s = tuple(range(n))
        w = [tuple(map(int, t)) + s[5:] for t in ("01234", "12034", "30421",
                                                "10234", "02431", "31024")]
        assert all(sorted(x) == sorted(y) for x, y in zip(zip(*w[:3]), zip(*w[3:])))
        c = [u for u in permutations(s) if is_cycle(u)]
        for q in w[1:3] + w[4:]:
            assert any(is_cycle(tuple(u.index(i) for i in q)) for u in c)
    print("Both five-letter relations and all cycle decompositions verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the assertions are checked.")
    rows = list(four.terms())
    assert len(rows) == 144
    four.check_marked(rows)
    four.check_binary(rows)
    print("Dimension 4 verified. Both the integer and parity identities hold.")
    five.main()
    six()
    seven()
    word_check()

