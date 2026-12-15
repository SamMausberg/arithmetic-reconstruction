"""Independent small-field checks for Theorems 3.3 and 3.4.

Check all unordered triples (with repetitions) of intervals of subspaces of
the three-dimensional binary space, including degenerate endpoints. Evaluate
the pencil at a primitive root of x^4+x+1. No minor has degree above three,
so the rank equals the generic rank. Test whether the identity lies in the
span of allowed rank-one maps. When it does, find an admissible coordinate
basis directly.
"""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter

def span(vectors):
    s = frozenset({0})
    for v in vectors:
        s |= frozenset(x ^ v for x in s)
    return s

def basis(vectors):
    s = set([0])
    b = []
    for v in vectors:
        if v in s:
            continue
        b.append(v)
        s |= {x ^ v for x in s}
    return tuple(b)

def dim(s):
    return len(s).bit_length()-1

def join(s,t):
    return frozenset(x^y for x in s for y in t)

def dot(x,y):
    return (x&y).bit_count() % 2

def mult4(a,b):
    x=0
    while b:
        if b&1:
            x ^= a
        b >>= 1
        a <<= 1
        if a >= 16:
            a ^= 19
    return x

p4 = [[mult4(a,b) for b in range(16)] for a in range(16)]
divide = [[p4[a][p4[b].index(1)] if b else 0 for b in range(16)] for a in range(16)]
def rank4(q):
    reduced = {}
    for v in q:
        for i,x in enumerate(v):
            if not v[i]:
                continue
            if i not in reduced:
                reduced[i] = v
                break
            w=reduced[i]
            mul=p4[divide[v[i]][w[i]]]
            v=[a^mul[b] for a,b in zip(v,w)]
    return len(reduced)

space=frozenset(range(8))
subspaces=sorted({span(b) for b in combinations_with_replacement(space,3)},key=lambda s:(len(s),sorted(s)))
B={s:basis(s) for s in subspaces}
perp={s:basis(x for x in space if all(not dot(x,y) for y in s)) for s in subspaces}
intervals=[(s,t) for s in subspaces for t in subspaces if s<=t]
bases=[b for b in combinations(range(1,8),3) if span(b)==space]
n=len(intervals)
bases_for={}
terms_for={}
for j,(lo,hi) in enumerate(intervals):
    bases_for[j]={i for i,b in enumerate(bases) if lo <= span(x for x in b if x in hi)}
    terms_for[j]={sum((x if (y >> i) & 1 else 0) << (3*i) for i in range(3))
                  for x,y in product(range(1,8), repeat=2) if x in hi or all(not dot(y,a) for a in lo)}

def defect(t):
    a,b,c=t
    return dim(a&join(b,c))-dim(join(a&b,a&c))

def price(t):
    a,b,c=t
    return dim(join(join(a,b),c))-dim(a&b&c)+defect(t)

def evaluate(j):
    a,b,c=j
    lo,hi=zip(*(intervals[i] for i in j))
    aa,bb,cc=lo
    x,y,z=hi
    terms=terms_for[a]&terms_for[b]&terms_for[c]
    ident=1+16+256
    feasible=len(basis(terms))==len(basis(terms|{ident}))
    assert feasible == (aa & join(bb,cc) <= join(x&y,x&z))
    mids=[[r for r in subspaces if u<=r<=v] for u,v in zip(lo,hi)]
    e,p=zip(*[(defect(t),price(t)) for t in product(*mids)])
    if feasible:
        assert bases_for[a]&bases_for[b]&bases_for[c]
        assert min(e)==0
    else:
        assert not (bases_for[a]&bases_for[b]&bases_for[c])
    mat=[[dot(s,t)*(2 if (i,k)==(0,1) else 1) for i in range(3) for s in B[lo[i]]]
             for k in range(3) for t in perp[hi[k]]]
    assert min(p)==rank4(mat)
    return feasible
if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(len(subspaces),'subspaces,',len(intervals),'intervals')
    print(Counter(evaluate(j) for j in combinations_with_replacement(range(n),3)))
