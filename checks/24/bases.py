"""Finite tests for the revised storage, price and completion arguments."""
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from math import comb
from operator import xor


def binary_rank(vectors):
    basis = {}
    for x in vectors:
        while x:
            pivot = x.bit_length()
            if pivot not in basis:
                basis[pivot] = x
                break
            x ^= basis[pivot]
    return len(basis)


def rank_mod(vectors, p):
    rows = {}
    for x in vectors:
        for j, y in rows.items():
            if x[j]:
                x = [(a-x[j]*b) % p for a, b in zip(x, y)]
        if any(x):
            j = next(i for i, a in enumerate(x) if a)
            rows[j] = [(a*pow(x[j], -1, p)) % p for a in x]
    return len(rows)


def pair_closure(R):
    """All triples whose three projections occur."""
    answer = [set(t[i] for t in R) for i in range(3)]
    edges = list(combinations(range(3), 2))
    pairs = [{(t[i], t[j]) for t in R} for i,j in edges]
    return {x for x in product(*answer)
            if all((x[i], x[j]) in P for (i,j), P in zip(edges, pairs))}


def readers():
    inputs = list(product(range(2), repeat=3))
    plans = [(i, j) for i in range(3) for j in (0, 1)]
    images = [{tuple(t[i]^j for i, j in sched) for t in inputs}
              for sched in product(plans, repeat=3)]
    for mask in range(256):
        R = {x for i, x in enumerate(inputs) if mask >> i & 1}
        C = pair_closure(R)
        assert R <= C == pair_closure(C)
        assert all((R <= J) == (C <= J) for J in images)
    # All adaptive 2-step address trees on 3 cells, numbered by their replies.
    trees = [tuple(2*t[i]+t[j if t[i] else k] for t in inputs)
             for i, j, k in product(range(3), repeat=3) if i != j and i != k]
    for sched in product(trees, repeat=3):
        J = set(zip(*sched))
        assert pair_closure(J) == J
    print('Pair closure: 256 relations x 216 one-step plans,',
          len(trees)**3, 'adaptive two-step plans.')


def wedges():
    tested = 0
    for k in range(3, 9):
        for a in range(1, k - 1):
            # In the ordinary exterior coordinate basis, w_U is a boundary.
            faces = list(combinations(range(k), a))
            width = len(faces)
            vectors = []
            for U in combinations(range(k), a+1):
                w = sum(1 << faces.index(F) for F in combinations(U, a))
                copies = [w << (i*width) for i in range(k-1)]
                copies.append(reduce(xor, copies))
                vectors.extend((U, copies[j]) for j in U)
            assert len(vectors) == k*comb(k-1, a)
            assert binary_rank(x for _, x in vectors) == (k-1)*comb(k-1, a)
            for i in range(k):
                query = [x for U, x in vectors if i not in U]
                assert binary_rank(query) == len(query) == (k-1)*comb(k-2, a)
                tested += 1
    print('Exterior storage: full rank and', tested, 'reader bases over F2.')


def laws():
    """Exhaust all cheap support-three solutions for the empty and singleton tests."""
    for p in (2, 3, 5):
        full = (1,)*4
        pts = [x for x in product(range(2), repeat=4) if x != full]
        actual = set()
        for S in combinations(pts, 3):
            for w in product(range(1,p), repeat=3):
                if sum(w)%p != 1:
                    continue
                if all(sum(a*b for a,b in zip(w,col))%p == 1 for col in zip(*S)):
                    actual.add(tuple(zip(S,w)))
        predicted = set()
        for labels in combinations(range(4), 2):
            functions = (0,1,2,3) if p == 2 else (0,1,2)
            for maps in product(functions, repeat=2):
                rows = []
                for z in range(1,4):
                    values = [1-((z&a).bit_count()%2) for a in maps]
                    for i,j in enumerate(labels):
                        values.insert(j,1-((z >> i)&1))
                    rows.append((tuple(values), -(-1)**z.bit_count() % p))
                predicted.add(tuple(sorted(rows)))
        assert actual == predicted
        print('Extremal laws at r=2 on four bits over F%d:' % p, len(actual))


def empty_mass():
    # Subspaces of a binary three-space, represented by tuples of vectors.
    V = {0,1,2,3,4,5,6,7}
    sub = {tuple(sorted(V))}
    sub.update((0,x) for x in range(1,8))
    sub.update(tuple(sorted((0,x,y,x^y))) for x,y in combinations(range(1,8),2))
    tested = sharp = 0
    for x in (2,4):
        for n in range(2, min(x+1, 4)+1):
            for S in combinations_with_replacement(sub,n):
                # Inclusion-exclusion with denominator x^3.
                m = sum((-1)**i*x**(3-binary_rank(sum(J,())))
                        for i in range(n+1) for J in combinations(S,i))
                low = x*(x-1)*(x-n+1)
                assert m >= low
                extremal = (len(set(S)) == n and all(len(A)==2 for A in S)
                            and binary_rank(sum(S,())) == 2)
                assert (m==low) == extremal
                tested += 1
                sharp += int(extremal)
    print('No-success bound in dimension three:', tested, 'families,', sharp, 'sharp.')


def rectangles():
    for q in range(3,7):
        rows = []
        for a,b in combinations(range(q), 2):
            for c,d in combinations(range(q), 2):
                if len({a,b,c,d}) == 4:
                    rows.append([((x==a)-(x==b))*((y==c)-(y==d))
                                 for x,y in product(range(q), repeat=2)])
        for p in (2,3,5,7):
            rank = rank_mod(rows,p)
            assert rank == (0 if q==3 else q*(q-1)-2*q+1)
    print('Rectangle span over F2, F3, F5, F7: fails at three colours, full at 4,5,6.')


def terminal():
    # Partition matroids with both unequal slopes and two nonintegral slopes
    # strictly between consecutive integers after multiplication by the length.
    for blocks in ((2,3), (2,4), (2,3,4)):
        freq = [(1,b) for b in blocks]
        for t in range(1,6):
            states = ([(0,)*b] for b in blocks)
            opts = []
            for ((_, b), start) in zip(freq, states):
                S = set(start)
                for _ in range(t):
                    S = {tuple(a+(i==j) for i,a in enumerate(x))
                         for x in S for j in range(b)}
                opts.append(S)
            for b,S in zip(blocks, opts):
                best = min(sum(a*a for a in x) for x in S)
                for x in S:
                    gap = sum(a*a for a in x)-best
                    mistakes = sum(a<t//b or a>(t+b-1)//b for a in x)
                    assert gap >= mistakes and (gap==0)==(mistakes==0)
    print('Quadratic interval loss: tested all block counts through length five.')



def fixed_field_edges():
    """Check the signed sums and the two isolating directions at each vertex.

    Polynomial basis fields use x^d + sum_i digits[i] x^i, digits little endian.
    Rank tests below verify the required properties directly in the prime field.
    """
    count = 0
    for p, constants in [(2, [3,5,3,3]), (3,[5,7,5,11]), (5,[2,21,7,6])]:
        for d, code in enumerate(constants, start=4):
            poly = [code // (p**i) % p for i in range(d)]

            def mul(x, y):
                z = [0]*(2*d-1)
                for i,a in enumerate(x):
                    for j,b in enumerate(y):
                        z[i+j] += a*b
                for h in range(2*d-2,d-1,-1):
                    for i,a in enumerate(poly):
                        z[i+h-d] -= a*z[h]
                return [a%p for a in z[:d]]

            def add(x, y, m=1):
                return [(a+m*b)%p for a,b in zip(x,y)]

            def rank(rows):
                return rank_mod(rows, p)

            K = [[int(i==j) for i in range(d)] for j in range(d)]
            E = {}
            for i,a in enumerate(K):
                for j,b in enumerate(K + [add(K[0],K[1])]):
                    E[i,j+d] = mul(a,b)+mul(reduce(mul,[a]*p),b)

            def sums(weights, orders):
                rows = [[0]*orders for _ in range(orders+1)]
                for (i,j),v in weights.items():
                    rows[i] = add(rows[i], v)
                    rows[j] = add(rows[j], v, -1)
                return rows

            old = sums(E,2*d)
            assert rank(old)==2*d-1
            h = next(e for e in E if e[1] < d+2 and rank(old+[E[e]])==2*d)
            F = E.copy()
            F[h] = add(F[h], F[h])
            for extra in (0,1):
                n = 2*d+extra
                lines = {e:v+[0]*extra for e,v in E.items()}
                vals = {e:v+[0]*extra for e,v in F.items()}
                if extra:
                    i,j = next(e for e in F if e!=h)
                    lines[i,n] = vals[i,n] = vals.pop((i,j))
                    lines[n,j] = vals[n,j] = lines.pop((i,j))[:-1]+[1]
                sums_v = sums(vals,n)
                assert sum(any(v) for v in vals.values()) == d*(d+1)+extra-(p==2)
                assert rank(sums_v) == n and not any(reduce(add,sums_v))
                stars = [[v for e,v in lines.items() if i in e] for i in range(n+1)]
                for i,j in combinations(range(n+1),2):
                    r = rank(stars[i])+rank(stars[j])-rank(stars[i]+stars[j])
                    assert r == int((i,j) in lines or (j,i) in lines), (p,d,extra,i,j,r)
                forced = set()
                for i in range(n+1):
                    local = set()
                    for e in lines:
                        if i in e and any(vals[e]):
                            omit = [v for f,v in lines.items() if f!=e and i in f]
                            if rank(omit+[sums_v[i]]) > rank(omit):
                                local.add(e)
                    assert len(local) >= 2
                    forced |= local
                assert forced == {e for e,v in vals.items() if any(v)}
                count += 1
    print('SX: pair intersections, full span, edge and reader witnesses on', count,
          'examples for q=2,3,5, d=4..7 and both parities.')


if __name__ == '__main__':
    readers()
    wedges()
    laws()
    empty_mass()
    rectangles()
    terminal()
    fixed_field_edges()
