"""Elementary divisors for the two graph pairs in Proposition 6.2.

After the common domain shear the map is identity times a monomial map.
Compute images in the power basis with arithmetic in R/pi^j. Each nonzero
entry pi^d contributes max(0,j-d) to the length of the image. Recover the
elementary divisors independently by finite differences of these lengths.
"""
from itertools import product
from collections import Counter

def powers(p, permutation):
    t, u = (1, 2), (5, 4)
    data = {}
    for i in product(range(p), repeat=2):
        j = tuple(i[permutation.index(r)] for r in range(2))
        d = sum(x*y for x, y in zip(i, u)) - sum(x*y for x, y in zip(j, t))
        assert j not in data and d >= 0
        data[j] = d
    return data

def profile(p, sigma):
    matrix = powers(p, sigma)
    top = max(matrix.values())
    lengths = [p**2 * sum(max(0, level-d) for d in matrix.values())
               for level in range(top+2)]
    rises = [y-x for x,y in zip(lengths, lengths[1:])]
    out = Counter({d: value-(rises[d-1] if d else 0) for d, value in enumerate(rises)})
    assert all(v >= 0 for v in out.values())
    assert sum(out.values()) == p**4 and out[0] == p**2
    assert top == 6*(p-1) and sum(d*v for d,v in out.items()) == 3*p**4*(p-1)
    assert all(out[d] == out[top-d] for d in out)
    return out

for p in (3,5,7,11,13,17,19,23):
    first,second = [profile(p,s) for s in ((0,1),(1,0))]
    for result,(a,b) in zip((first,second),((4,2),(3,3))):
        expected = Counter(a*i+b*j for i in range(p) for j in range(p))
        assert all(result[r] == p**2*expected[r] for r in range(6*(p-1)+1))
    assert first[2]==p**2 and not second[2]
    print(p,p**4,p**2,6*(p-1),3*p**4*(p-1),first[2],second[2])
