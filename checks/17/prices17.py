#!/usr/bin/env python3
"""Finite checks for section 6 of Inverting a tournament, Python 3.10+.

Binary rows are integer masks. Tests of complete constructions use exact
ranks at exhibited completions. Exhaustive minimization is confined to the
smaller component tests. No complexity or universal statement is inferred.
"""
from collections import deque
from itertools import product

if not __debug__:
    raise SystemExit("Requires Python assertions")


def bits(x):
    while x:
        i = x.bit_length() - 1
        yield i
        x ^= 1 << i


def basis(rows):
    pivots, independent = {}, []
    for x in rows:
        y = x
        while y:
            p = y.bit_length()
            if p not in pivots:
                pivots[p] = y
                independent.append(x)
                break
            y ^= pivots[p]
    return independent


def rank(rows):
    return len(basis(rows))


def outer(rows, idx):
    mask = sum(1 << i for i in idx)
    for i in idx:
        rows[i] ^= mask


def schur(K, pairs, choice):
    a = len(pairs)
    rows = [0]*(4*a) + [r << (4*a) for r in K]
    for j, (u, v) in enumerate(pairs):
        coords = [j] + [a + 3*j + l for l in range(3)]
        if choice >> j & 1:
            rows[j] |= 1 << j
        for i in coords[1:]:
            for w in (j, 4*a+u, 4*a+v):
                rows[w] |= 1 << i
                rows[i] |= 1 << w
    return rows


def rectangular(m, gates, h, b, raw=None):
    """Build M and list its scalar holes and shared positions.

    Gates are pairs (i,j) for AND, or (i,None) for NOT.
    raw overrides every local scalar hole, in order of construction.
    """
    val = [(h >> i) & 1 for i in range(m)]
    for i, j in gates:
        val.append(1-val[i] if j is None else val[i] & val[j])
    w = len(val)
    step = 2*w+3+2*m
    d = (m+1)*step + m
    P = [d-m+i for i in range(m)]
    rows = [1 << i for i in range(d)] + [0]*((m+1)*(m+2))
    nc = d
    holes = []
    def pos(r, c, value=1, free=False):
        if free:
            if raw is not None:
                value = raw >> len(holes) & 1
            holes.append((r,c))
        if value:
            rows[r] |= 1 << c
    def column(ones, free=None):
        nonlocal nc
        for v in ones:
            pos(v, nc)
        if free is not None:
            r, value = free
            pos(r, nc, value, True)
        nc += 1
    for c in range(m+1):
        o = c*step
        X = [o+i for i in range(w)]
        Y = [o+w+i for i in range(w)]
        s,v,t = o+2*w, o+2*w+1, o+2*w+2
        R = d+(m+2)*c
        pos(R, v)
        pos(R, t)
        pos(R+1, s)
        pos(R+1, v)
        for i in range(w):
            pos(R, X[i], val[i], True)
            pos(R+1, X[i])
            pos(R+1, Y[i], val[i], True)
            column([X[i],Y[i],s], (v,val[i]))
        for a,(i,j) in enumerate(gates,m):
            if j is None:
                column([X[i],X[a],t])
            else:
                column([X[a],Y[j],s], (X[i],val[j]))
        column([X[-1], v])
        for i in range(m):
            W,Z = t+1+2*i, t+2+2*i
            r = R+2+i
            pos(R+1, W)
            pos(r, W)
            pos(r, Z, val[i], True)
            pos(r, P[i])
            column([Y[i],Z], (W,val[i]))
    if raw is not None:
        assert len(holes) == 10
    marks = []
    for i in range(m):
        # Global entries are free in the template but set to b here.
        marks.append((P[i], nc))
        holes.append(marks[-1])
        column([c*step + 2*w+4+2*i for c in range(m+1)] +
               ([P[i]] if b >> i & 1 else []))
    return d, rows, nc, holes, marks, val[-1]


def rectangular_check():
    count = 0
    for b, raw in product(range(2), range(1024)):
        d, M, *_ = rectangular(1, [], 1, b, raw)
        r = rank(M)
        assert r >= d + (1-b)
        if r <= d+1:
            # A zero local block forces x=y=u=a=q=1 in that copy.
            assert raw & 31 == 31 or raw >> 5 == 31
        count += (r == d)
    assert count == 1
    print(2048, "fillings of two copies of the one-input verifier, one cost-d optimum")


def transpose(rows, n):
    T = [0]*n
    for i, row in enumerate(rows):
        for j in bits(row):
            T[j] |= 1 << i
    return T


def mixed_rank():
    """Two independent, possibly inconsistent, representative fillings.

    Sample also g_i which overlap off the selector pivots, and arbitrary
    numbers of rectangular lower rows and right columns. Check by direct
    elimination before and after the two projections in (tworectangles).
    """
    from random import Random
    rng = Random(903117)
    tested = 0
    for d in range(1, 9):
        for f in range(1, min(d, 4)+1):
            for active in range(1 << f):
                for _ in range(20):
                    n, m = rng.randrange(1, 5), rng.randrange(1, 6)
                    G = [(1 << i) | (rng.getrandbits(d-f) << f) for i in range(f)]
                    def filling():
                        R = []
                        for _ in range(n):
                            row = rng.getrandbits(d-f) << f
                            for i, g in enumerate(G):
                                row |= ((g & row).bit_count() & 1) << i
                            R.append(row)
                        L = [rng.getrandbits(m) for _ in range(d)]
                        residual = []
                        for row in R:
                            y = 0
                            for j in bits(row):
                                y ^= L[j]
                            residual.append(y)
                        M = [(1 << i) | (u << d) for i, u in enumerate(L)] + R
                        return M, rank(residual + [L[j] for j in bits(active)])
                    M1, r1 = filling()
                    M2, r2 = filling()
                    # Column order left, right. The first diagonal block
                    # contains D, the second C, with no diagonal holes.
                    Q = [u << (d+n) for u in M1] + transpose(M2, d+m)
                    for g in G:
                        outer(Q, list(bits(g)))
                    for j in bits(active):
                        outer(Q, [d+n+j])
                    assert rank(Q) == 2*d - active.bit_count() + r1 + r2
                    tested += 1
    print(tested, "two-rectangle rank identities including inconsistent fillings")


def verifier(m, selectors, acceptance):
    """Small circuits with the actual parity constraints on auxiliary inputs.

    The original input predicate is h[0], its negation, or h[0] AND h[1].
    """
    size = m + 2*len(selectors)
    gates = []
    def gate(i, j=None):
        gates.append((i,j))
        return size+len(gates)-1
    def xor(i,j):
        either = gate(gate(gate(i), gate(j)))
        not_both = gate(gate(i,j))
        return gate(either,not_both)
    accepted = (0 if acceptance == 'bit' else
                gate(0) if acceptance == 'not' else gate(0,1))
    for i, j in enumerate(selectors):
        k, t = m+i, m+len(selectors)+i
        accepted = gate(accepted, xor(xor(j,k),t))
    assert accepted == size+len(gates)-1
    return size, gates


def mixed_check():
    """Exhibited full symmetric lifts, exact ranks and order-independent data.

    Strip the switches and diagonals before comparing off-diagonal graphs.
    This checks the prescribed moves are the only graph changes across all
    settings and witnesses. No claim of exhaustive minimization on the lift.
    """
    tests = settings = 0
    for m, selectors, acceptance in [(1,[0],'not'), (2,[1],'bit'), (2,[1],'and')]:
        size,gates = verifier(m, selectors, acceptance)
        f = len(selectors)
        E = ((1 << m)-1) ^ sum(1 << j for j in selectors)
        tagged = E | (((1 << f)-1) << (m+f))
        inputs = [x for x in range(1 << size)
                  if rectangular(size, gates, x, x)[-1]]
        # Independently enumerate the original inputs and the required
        # parity bits. Check the gate encoding on the entire truth table.
        accepted_values = {'bit': (1, 1), 'not': (1, 0), 'and': (3, 3)}
        input_mask, target = accepted_values[acceptance]
        original = [h for h in range(1 << m) if (h & input_mask) == target]
        mask = (1 << f)-1
        def extend(h,k):
            selected = sum(((h >> j) & 1) << i for i,j in enumerate(selectors))
            t = mask ^ selected ^ k
            return h | (k << m) | (t << (m+f))
        assert set(inputs) == {extend(h,k) for h in original for k in range(1 << f)}
        common = None
        for z in range(1 << m):
            if z & ~E:
                continue
            for J in range(1 << f):
                def score(x):
                    return ((z^x)&E).bit_count() + sum(
                        1-((x>>selectors[i]) & 1) for i in bits(J))
                ell = min(map(score,original))
                expected = set()
                for h in original:
                    if score(h) == ell:
                        k = sum((1-((h >> j) & 1)) << i
                                for i,j in enumerate(selectors) if not (J >> i & 1))
                        expected.add(extend(h,k))
                covered = set()
                for w in inputs:
                    k = (w >> m) & ((1 << f)-1)
                    if k & J or score(w)!=ell or ((z^w)&tagged).bit_count()!=ell:
                        continue
                    d,M,nc,holes,marks,ok = rectangular(size,gates,w,w)
                    assert ok and rank(M)==d
                    nr = len(M)
                    step = (d-size)//(size+1)
                    s = 2*(size+len(gates))
                    # H before triplication.
                    H = [r << nr for r in M] + transpose(M,nc)
                    for i in range(f):
                        p = marks[m+i][0]
                        g = [p]
                        for c in range(size+1):
                            g += [c*step+s+3+2*(m+i), c*step+s]
                        outer(H,g)
                        if J>>i & 1:
                            outer(H,[nr+p])
                    assert rank(H)==2*d-J.bit_count()
                    repeat = lambda row: sum(7<<(3*i) for i in bits(row))
                    H = [r for row in H for r in [repeat(row)]*3]
                    distinguished = {j:(3*marks[j][0],3*(nr+marks[j][1]))
                                     for j in bits(tagged)}
                    for j in bits((z^w)&tagged):
                        outer(H, distinguished[j])
                    assert rank(H)==2*d-J.bit_count()+ell
                    pairs = [(3*i+a,3*(nr+j)+b) for i,j in holes
                             for a,b in product(range(3), repeat=2)
                             if (3*i+a,3*(nr+j)+b) not in distinguished.values()]
                    choice = sum(((H[u]>>v)&1)<<j for j,(u,v) in enumerate(pairs))
                    K = H[:]
                    for j in bits(choice):
                        outer(K,pairs[j])
                    N = schur(K,pairs,choice)
                    a = len(pairs)
                    assert rank(N)==2*a+2*d-J.bit_count()+ell
                    assert any(row>>i&1 for i,row in enumerate(N))
                    # Decode the old circuit input, in each intact local copy.
                    decoded = [row>>(4*a) for row in N[4*a:]]
                    for j,pair in enumerate(pairs):
                        if N[j] >> j & 1:
                            outer(decoded,pair)
                    assert decoded==H
                    M1 = [sum(((decoded[3*i]>>(3*(nr+j)))&1)<<j
                              for j in range(nc)) for i in range(nr)]
                    for c in range(size+1):
                        read = (M1[d+(size+2)*c]>>(step*c)) & ((1<<size)-1)
                        assert read==w
                    # Undo switches then compare the whole graph as sparse rows.
                    for j in bits(z):
                        outer(N,[4*a+u for u in distinguished[j]])
                    for j in bits(J):
                        off = 4*a+3*(nr+marks[m+j][0])
                        outer(N,[off,off+1,off+2])
                    graph = tuple(tuple(j for j in bits(row) if j>i)
                                  for i,row in enumerate(N))
                    if common is None:
                        common=graph
                    assert graph==common
                    covered.add(w)
                    tests += 1
                assert expected and covered == expected
                settings += 1
    print(tests, "full symmetric lifts with triple moves across", settings,
          "settings, including every tied minimizer")


def paths(n):
    """True graph distances by breadth-first search, without rank formulas."""
    positions = [(i,j) for i in range(n) for j in range(i,n)]
    moves = [sum(1 << k for k,(i,j) in enumerate(positions)
                 if (u >> i) & (u >> j) & 1) for u in range(1 << n)]
    dist = {0:0}
    queue = deque([0])
    while queue:
        x = queue.popleft()
        for a in moves[1:]:
            y = x^a
            if y not in dist:
                dist[y] = dist[x]+1
                queue.append(y)
    assert len(dist) == 1 << len(positions)
    first = {x:{u for u,a in enumerate(moves) if dist[x^a] == d-1} for x,d in dist.items()}
    for x,d in dist.items():
        Q = [0]*n
        for k in bits(x):
            i,j = positions[k]
            Q[i] |= 1 << j
            Q[j] |= 1 << i
        A = first[x]
        B = basis(sorted(A))
        r = len(B)
        assert rank(Q) == r
        alt = r >= 2 and (B[0]^B[1]) in A
        assert d == r + alt
        # Recover beta on B from shortest ordered pairs. In even ordinary
        # rank >=4, decode the 8-point affine truth table with one error.
        beta = []
        for u in B:
            seconds = first[x^moves[u]]
            row = 0
            for j,v in enumerate(B):
                val = int(v in seconds)
                if not alt and r >= 4 and r % 2 == 0:
                    L = [0]
                    for w in B[1:4]:
                        L += [l^B[0]^w for l in L]
                    # Seven lines of the Fano plane extrapolate the value
                    # at zero. A single error spoils at most three votes.
                    votes = [sum((v^L[k]) in seconds for k in triple)%2
                             for triple in ((1,2,3),(1,4,5),(2,4,6),(3,4,7),
                                            (1,6,7),(2,5,7),(3,5,6))]
                    val = sum(votes) >= 4
                if val ^ (not alt):
                    row |= 1 << j
            beta.append(row)
        # Invert beta and recover the columns of Q.
        table = {0:0}
        for u,row in zip(B,beta):
            table.update({key^row:value^u for key,value in table.items()})
        assert len(table) == 1 << r
        for i in range(n):
            assert table[sum(((u>>i)&1) << j for j,u in enumerate(B))] == Q[i]
    print(f"n={n}, {len(dist)} symmetric matrices recovered from shortest prefixes")


def envelope():
    for n in (1,2,3):
        count = 0
        for f in product(range(3), repeat=1 << n):
            if all(abs(a-f[x^(1 << i)]) <= 1 for x,a in enumerate(f) for i in range(n)):
                for x,a in enumerate(f):
                    assert min((x^y).bit_count()+b for y,b in enumerate(f)) == a
                count += 1
        print(f"n={n}, {count} Lipschitz tables with values 0,1,2")


if __name__ == '__main__':
    rectangular_check()
    mixed_rank()
    mixed_check()
    for n in range(1,6):
        paths(n)
    envelope()
