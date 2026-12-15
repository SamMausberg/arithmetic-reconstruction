"""Sharp rank and number of tests for the 252 branches in Appendix F.

Run with Python 3 and NumPy. All arithmetic is exact. Encode a+bi in F_9 as
a+9b with digits in 0..2, as in checks/18/ranks.py.
"""
from pathlib import Path
from itertools import combinations_with_replacement
from runpy import run_path
from collections import Counter
import numpy as np

source = run_path(str(Path(__file__).resolve().parents[1]/'18'/'ranks.py'))
K = source['K']
mod3 = source['mod3']
M = np.array([[mod3(z) for z in row] for row in source['mul']], dtype=np.uint8)
S = np.array([[mod3(z) for z in row] for row in source['sub']], dtype=np.uint8)
inv = np.zeros(81, dtype=np.uint8)
for x in K[1:]:
    inv[x] = next(y for y in K if M[x,y] == 1)
points = np.array(source['reps'](), dtype=np.uint8)
n = len(points)
assert n == 252


def rows(d):
    """Evaluations in the definition of E_d."""
    for j in range(d % 4, d+1, 4):
        for monomial in combinations_with_replacement(range(6), j):
            x = np.ones(n, dtype=np.uint8)
            for i in monomial:
                x = M[x, points[:,i]]
            yield x


def insert(pivots, x):
    for i,v in pivots.items():
        if x[i]:
            x = S[x, M[x[i],v]]
    if not x.any():
        return False
    j = x.nonzero()[0][0]
    pivots[j] = M[inv[x[j]],x]
    return True


def basis(space):
    out = {}
    for row in space:
        insert(out,row)
    return out


def dot(x,y):
    z = M[x,y]
    return int((z%9).sum())%3 + 9*(int((z//9).sum())%3)


def orthogonal(pivots, length):
    """One independent relation per free column, by back substitution."""
    for j in range(length):
        if j in pivots:
            continue
        x = np.zeros(length, dtype=np.uint8)
        x[j] = 1
        for i,v in reversed(pivots.items()):
            x[i] = S[0,dot(x,v)]
        assert all(not dot(x,v) for v in pivots.values())
        yield x


def words(vectors):
    out = np.zeros((1,n), dtype=np.uint8)
    for v in vectors:
        out = np.vstack([S[out,M[a,v]] for a in K])
    return out


def minimum_words():
    dual = list(orthogonal(basis(rows(6)),n))
    assert len(dual) == 7
    counts = Counter()
    shortest = []
    # Normalize the first nonzero coefficient to one. Split the suffix
    # into two blocks to avoid forming the whole projective space at once.
    for j,v in enumerate(dual):
        right = words(dual[max(j+1,4):])
        for left in words(dual[j+1:4]):
            batch = S[S[v,left],right]
            weights = np.count_nonzero(batch,axis=1)
            hist = np.bincount(weights,minlength=n+1)
            counts.update({int(i):int(hist[i]) for i in hist.nonzero()[0]})
            shortest.extend(batch[weights==189])
    assert sum(counts.values()) == (9**7-1)//8
    assert min(counts) == 189 and counts[189] == 252
    print('projective words',sum(counts.values()),'minimum',min(counts),
          'multiplicity',len(shortest))
    return shortest


def projections():
    words189 = minimum_words()
    selected = {}
    picks = [j for j,w in enumerate(words189) if insert(selected,w)]
    assert len(picks) == 7
    print('indices starting at zero',picks)
    for d in (6,5,4):
        small = list(basis(rows(d-4)).values())
        big = list(basis(rows(d)).values())
        observed = {}
        answers = []
        for j in picks:
            cut = words189[j] != 0
            assert len(basis(v[cut] for v in small)) == len(small)
            restriction = basis(v[cut] for v in big)
            # Annihilator of the restricted space, extended by zero.
            for row in orthogonal(restriction,189):
                v = np.zeros(n,dtype=np.uint8)
                v[cut] = row
                insert(observed,v)
            answers.append(len(observed))
        print('degree',d+4,'lower rank',len(small),'projection ranks',answers)
        assert len(observed)+len(big) == n


if __name__ == '__main__':
    projections()
