"""KP incidence exception in review/24/Backwards.md. All pairs for q=5, m=2, n=5."""
from itertools import product
from extension import proj

q, n = 5, 5
nodes = range(q)
points = list(proj(q,n))


def pair(f,i):
    return (sum(a*i**d for d,a in enumerate(f)) % q,
            sum(d*f[d]*i**(d-1) for d in range(1,n)) % q)


def mul(a,v):
    return tuple(a*x % q for x in v)


def span(vs):
    vectors = {(0,)*n}
    for v in vs:
        vectors = {tuple((a*x+y) % q for x,y in zip(v,w))
                   for a in nodes for w in vectors}
    return vectors


# Assign first three polynomial coordinates in the desired flag.
L = {(i,j): next(f for f in points if pair(f,i) == pair(f,j) == (0,0))
     for i,j in product(nodes,repeat=2) if 0 < i < j}
triples = [L[1,2], L[1,3], L[2,3]]
base = span(triples)
assert len(base) == q**3
fourth = next(v for v in points if v not in base and
              all(L[i,4] not in span(triples+[v]) for i in range(1,4)))
# First three-space through L[1,2] missing L[1,3], L[2,3].
joined = tuple((x+y) % q for x,y in zip(L[1,3],L[2,3]))
basis = [fourth, joined, L[1,2], L[1,3]]
four = span(basis)
basis.append(next(v for v in points if v not in four))
assert len(span(basis)) == q**5

count, hit = 0, 0
for x in points:
    f = tuple(sum(x[i]*basis[i][j] for i in nodes) % q for j in nodes)
    h = max(i for i in nodes if x[i])
    free = [i for i in nodes if i != h]
    labels = [pair(f,i) for i in nodes]
    bad = [i for i in free if labels[i] == (0,0)]
    assert len(bad) < 2 or len(bad) == 2 and bad[0] == free[0]
    col = [(0,0)]*n
    if bad:
        g = next(v for v in proj(q,2) if all(mul(a,v) != labels[i]
                 for a in range(1,q) for i in free))
        col[bad[-1]] = g
        if len(bad) == 2:
            col[bad[0]] = next(v for v in proj(q,2) if v != g)
            hit += 1
    for y in points:
        if sum(u*v for u,v in zip(x,y)) % q:
            continue
        j = next(i for i in nodes if y[i])
        assert j != h
        assert any((labels[j][d]+sum(y[i]*col[i][d] for i in nodes))%q for d in range(2))
        count += 1
assert count == 781*156 and hit > 0
print('KP q=5, m=2, n=5:',count,'incidences and',hit,'points with two vanishing free labels')
