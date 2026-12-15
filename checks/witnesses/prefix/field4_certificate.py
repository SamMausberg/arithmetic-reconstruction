"""Independent finite checks for the rank-four universal prefix theorem.

Run with Python 3. Only the standard library is needed. Each multiplier
word records four X coordinates followed by four Y coordinates.
"""

from collections import Counter
from itertools import combinations, permutations, product


I = tuple(range(4))
MULTIPLIER = """
00121323 00123123 00132123 00132213 00133221 00213321 00223113 00231123
00231132 00232131 00233112 00233121 00233211 00313122 00321123 00323121
00332121 00332211 01013223 01021233 01021332 01023123 01031223 01031322
01032213 01102332 01122033 01122303 01123032 01132203 01132320 01133220
01202133 01203123 01210233 01212303 01220133 01220313 01221033 01221303
01223013 01223310 01230321 01231032 01232103 01233210 01301223 01302321
01303221 01312032 01313220 01330212 01330221 01332021 01332120 01332201
02012133 02012313 02013123 02021313 02021331 02031132 02032131 02033112
02033121 02110323 02201133 02201331 02203113 02210313 02213013 02213301
02230113 02231103 02303121 02330121 02330211 02331120 03011223 03021123
03022113 03023121 03102132 03103122 03110322 03112023 03113022 03130122
03132021 03132120 03132210 03202311 03203112 03203121 03210213 03210321
03211230 03213012 03213120 03220311 03231120 03232101 03310122 03320112
10013223 10023123 10032123 10213023 10220133 10220313 10312023 10320123
10322103 10322301 10330122 11023023 11023320 11030322 11032320 11200233
11200323 11203320 11220303 11223300 11230203 11230302 11230320 11232300
11233020 11300322 11302203 11320023 11330220 12100233 12130023 12200313
12230130 12230301 12230310 12300123 12300321 12302103 12330021 12332100
13012302 13132002 13132020 13210023 13220013 13230210 13231002 13320102
20012133 20012331 20021313 20023113 20023131 20031123 20032113 20201331
20203131 20210133 20210313 20213103 20230113 20231031 20231130 20320113
20330112 20330211 21001323 21002133 21003123 21010233 21010323 21020133
21023103 21030123 21030213 21030321 21031032 21031230 21032301 21033120
21033210 21100323 21130203 21130302 21130320 21200313 21201033 21201303
21203013 21230031 21230130 21233100 21320103 21330021 21330201 22001313
22003131 22030113 22030131 22031103 22100313 22110033 22130013 22130103
23010321 23012103 23013210 23021103 23021301 23030121 23031120 23110023
23130102 23130120 23130201 23200113 23201103 23203101 23210130 23230110
23312001 23320110 30120123 30120321 30220113 30220131 30231012 30231102
30232101 31002123 31003122 31010223 31012023 31012320 31030221 31032021
31032120 31102023 31130022 31130220 31132002 31210023 31210203 31210302
31213200 31220103 31220310 31223100 31230201 31230210 31232100 31300122
31310202 31312002 32003121 32030121 32102103 32102301 32103210 32110203
32130102 32210013 32211003 32231001 32301120 33001122 33010122 33102120
33110022 33200121 33210012 33210021 33210102
"""


def sign(w):
    if len(set(w)) < 4:
        return 0
    return (-1)**sum(w[i] > w[j] for i, j in combinations(I, 2))


def terms():
    """Expand the determinant of the four normals."""
    for h in permutations(I):
        if any(h[i] == i for i in I):
            continue
        choices = [tuple(permutations(sorted(set(I) - {i, h[i]}))) for i in I]
        for coordinates in product(*choices):
            x, y = zip(*coordinates)
            c = sign(h)
            for i in I:
                c *= sign((i, x[i], y[i], h[i]))
            yield x, y, c


def cofactor(w, s):
    """Contributions of a word to the one-slot alternation."""
    for j in I:
        c = sign(w[:s] + (j,) + w[s+1:])
        if c:
            yield w[s], j, c


def check_marked(F):
    for s in I:
        result = Counter()
        for x, y, c in F:
            for i, j, a in cofactor(x, s):
                for k, l, b in cofactor(y, s):
                    result[i, j, k, l] += c*a*b
        expected = Counter()
        for i in I:
            for j in I:
                if i != j and s not in {i, j}:
                    expected[i, i, j, j] += 4
                    expected[i, j, j, i] -= 4
        assert {k: c for k, c in result.items() if c} == dict(expected)


def signature(x, u):
    """Four distinct unordered pairs index the rows of a quadratic minor."""
    pairs = {tuple(sorted((a, b))) for a, b in zip(x, u)}
    return tuple(sorted(pairs)) if len(pairs) == 4 else None


def check_binary(F):
    parity = set()
    words = MULTIPLIER.split()
    assert len(words) == 277
    for word in words:
        uv = tuple(map(int, word))
        assert sorted(uv) == sorted(I+I)
        for x, y, c in F:
            assert c in (-1, 1)
            p = signature(x, uv[:4])
            q = signature(y, uv[4:])
            if p and q:
                parity.symmetric_difference_update({(p, q)})
    squares = tuple((i, i) for i in I)
    assert parity == {(squares, squares)}


if __name__ == "__main__":
    trial = list(terms())
    assert len(trial) == 144
    check_marked(trial)
    check_binary(trial)
    print("Checked the four marked identities over the integers")
    print("Checked all 39,888 binary terms, leaving only the product of square minors")
