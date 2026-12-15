"""Independent checks for split recognition and the degree-two count.

No third-party modules. Run with Python 3.10+ and assertions enabled.
"""
from functools import lru_cache
from itertools import combinations, product
from random import Random

if not __debug__:
    raise RuntimeError("This program requires assertions.")


def literal(v, name):
    return (v >> (name//2) & 1) ^ (name & 1)


def independent_sets(graph):
    @lru_cache(None)
    def total(mask):
        if not mask:
            return 1
        i = (mask & -mask).bit_length()-1
        mask ^= 1 << i
        return total(mask)+total(mask & ~graph[i])
    return total((1 << len(graph))-1)


def test_digits(n, clauses):
    groups = n+len(clauses)
    size = 2*n+3*len(clauses)
    edges = set()
    for i in range(n):
        edges.add((2*i,2*i+1))
    for c, terms in enumerate(clauses):
        first = 2*n+3*c
        edges.update(combinations(range(first, first+3), 2))
        for k in range(3):
            for j in range(k+1):
                t = terms[j]
                bad = (j < k) ^ (t & 1)
                edges.add((2*(t//2)+bad, first+k))
    copies = size + 1
    r = (1 << copies)-1
    expanded = [0]*(copies*size)
    for i,j in edges:
        for offset in range(copies):
            expanded[copies*i+offset] |= r << (copies*j)
            expanded[copies*j+offset] |= r << (copies*i)
    result = independent_sets(expanded)
    assert result < r**(groups+1)
    assignments = sum(all(any(literal(v,t) for t in cl) for cl in clauses)
                      for v in range(1 << n))
    assert result//r**groups == assignments


def test_split(tables, m, real):
    """Tables appear in public cube order. The only oracle predicate
    compares the distances of two answer occurrences to one.
    """
    words = range(1 << m)
    bits = [1 << i for i in range(m)]
    full = len(words)-1

    def near(x, a, y, b):
        assert x != y
        return ((((x^y) & real) == 0 and a[0] == b[0]) or
                (((x^y) & (real^full)) == 0 and a[1] == b[1]))

    # Direct section feasibility from all pairs of binary functions.
    direct = 0
    for bits_on_left in range(1 << (1 << real.bit_count())):
        left_words = [w for w in words if w & real == w]
        first = {u:(bits_on_left >> k & 1) for k,u in enumerate(left_words)}
        possible = {}
        for x in words:
            j = x & ~real
            choices = {b for a,b in tables[x] if a == first[x & real]}
            possible[j] = possible.get(j, {0,1}) & choices
        prod = 1
        for vals in possible.values():
            prod *= len(vals)
        direct += prod

    edges = {(i,j) for i,j in combinations(bits,2)
             if any(near(0,a,i+j,b) for a in tables[0] for b in tables[i+j])}
    left = 1 + sum(j for i,j in edges if i == 1)
    valid = left != full and all(((i,j) in edges) == (bool(i & left)==bool(j & left))
                                for i,j in combinations(bits,2))
    if not valid:
        assert direct == 0
        return False
    assert left in (real,full^real)
    for flip, block in enumerate((real,full^real)):
        for fixed in words:
            if fixed & ~block:
                continue
            places = [x for x in words if x & block == fixed]
            support = set.intersection(*({a[flip] for a in tables[x]} for x in places))
            for x in places:
                y = next(y for y in places if y != x)
                for a in tables[x]:
                    retained = all(any(near(x,a,z,b) for b in tables[z])
                                   for z in places if z != x)
                    assert retained == (a[flip] in support)
                    if not retained:
                        continue
                    for b in tables[x]:
                        common = any(near(x,a,y,c) and near(x,b,y,c) for c in tables[y])
                        assert common == (a[flip] == b[flip])
    return True


if __name__ == '__main__':
    triples = list(product(range(4), repeat=3))
    for terms in triples:
        test_digits(2, (terms,))
    for pair in combinations(triples, 2):
        test_digits(2, pair)
    for terms in triples:
        test_digits(2, (terms, terms))
    print("2144 one- and two-clause formulas on two variables, direct twin-graph counts")
    possible = [tuple((a,b) for a,b in product(range(2),repeat=2)
                      if mask >> (2*a+b) & 1) for mask in range(1,16)]
    assert all(test_split(t,2,1) for t in product(possible,repeat=4))
    print("50625 nonempty binary two-bit tables, all support tests and same-input comparisons")
    rng = Random(836144)
    accepted = 0
    for m in (3,4):
        for _ in range(5000):
            tables = [rng.choice(possible) for _ in range(1<<m)]
            real = rng.randrange(1, (1<<m)-1)
            accepted += test_split(tables,m,real)
    print("10000 three- and four-bit tables,",
          accepted, "exact splits and", 10000-accepted,
          "correct infeasibility rejections")
