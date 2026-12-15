"""Compare the lifting test on triples with each degree-four orbit of Paper XVIII."""
from collections import Counter
from itertools import product, combinations
from pathlib import Path
from runpy import run_path

lib = run_path(str(Path(__file__).resolve().parents[1] / '18' / 'ranks.py'))
K, unit, bar, dot, pr, mod3, sub, reps, matrix = (
    lib[key] for key in 'K unit bar dot pr mod3 sub reps matrix'.split())

def conj(x):
    return tuple(map(bar, x))

def incident(M, x):
    y = [dot(row, x) for row in M]
    z = conj(x)
    i = next(i for i in range(3) if unit(z[i]))
    return all(not unit(sub[pr(z[i], v)][pr(y[i], w)]) for v, w in zip(y, z))

points = [x for x in product(K, repeat=3)
          if next((v for v in x if v), 0) == 1 and not unit(dot(conj(x), x))]
assert len(points) == 28
blocks = set()
for m in reps():
    M = matrix(m)
    block = tuple(i for i, x in enumerate(points) if incident(M, x))
    assert len(block) == 4
    blocks.add(block)
assert len(blocks) == 252
pairs = Counter(pair for b in blocks for pair in combinations(b, 2))
assert len(pairs) == 378 and set(pairs.values()) == {4}
triples = Counter(t for b in blocks for t in combinations(b, 3))
assert len(triples) == 1008 and set(triples.values()) == {1}
gram = [[dot(conj(x), y) for y in points] for x in points]
for i,j,l in combinations(range(28), 3):
    z = pr(gram[i][j], gram[j][l], gram[l][i])
    assert unit(z)
    assert (mod3(z) == mod3(bar(z))) == ((i,j,l) in triples)
print("28 isotropic lines, 252 distinct conics of size 4")
print("378 pairs of lines, each in 4 conics")
print("3276 triple tests, 1008 in a unique conic, 2268 excluded")

