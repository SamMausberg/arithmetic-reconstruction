"""Independent binary checks of the cycle formula in ED, §5.

All spaces are spans of bit vectors.  The predicted excess is calculated by
linear systems for truncated lifts, without using a cycle decomposition.
Small instances use *all* rank-one directions and a breadth-first search or
minimize the defect directly by subspace enumeration.  Larger instances
include explicit bases witnessing two-chain cancellation.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, product
from random import Random


def dot(x, y):
    return (x & y).bit_count() & 1


def xor(vals):
    v = 0
    for w in vals:
        v ^= w
    return v


def bits(x):
    while x:
        i = x.bit_length() - 1
        yield i
        x ^= 1 << i


def image(cols, x):
    return xor(cols[i] for i in bits(x))


def tr(cols, n):
    return tuple(sum(((v >> i) & 1) << j for j, v in enumerate(cols))
                 for i in range(n))


def reduce(v, basis):
    for w in basis:
        v = min(v, v ^ w)
    return v


def basis(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length() - 1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return tuple(pivots[i] for i in sorted(pivots, reverse=True))


def independent(vectors, given=()):
    a = basis(given)
    for v in vectors:
        if reduce(v, a):
            yield v
            a = basis(a + (v,))


def rank(vectors):
    return len(basis(vectors))


def ker(cols):
    """Kernel of a matrix specified by columns."""
    pivots = {}
    out = []
    for j, v in enumerate(cols):
        t = 1 << j
        while v:
            i = v.bit_length() - 1
            if i not in pivots:
                pivots[i] = v, t
                break
            w, s = pivots[i]
            v, t = v ^ w, t ^ s
        if not v:
            out.append(t)
    return tuple(out)


def std(d):
    return tuple(1 << j for j in range(d))


def span(u):
    return tuple(image(u, i) for i in range(1 << len(u)))


@lru_cache(None)
def spaces(n):
    if n == 0:
        return ((),)
    prev = spaces(n-1)
    return prev + tuple(((1 << (n-1)) | v,) + b for b in prev
                        for v in range(1 << (n-1)) if v == reduce(v, b))


def meet(u, w):
    mask = (1 << len(u))-1
    return tuple(image(u, x & mask) for x in ker(u+w))


def contain(w, u):
    return all(not reduce(x, w) for x in u)


def order_data(n, f, li, pi):
    """Theorem 5.1.  pi[j] lists linear forms cutting out U_j in F2^n."""
    c = sum(li, ())
    r = sum(pi, ())
    s = tuple(image(f, x) for x in c)
    m = tuple(sum(dot(y, z) << i for i, y in enumerate(r)) for z in s)
    ft = tr(f, n)
    sp = tuple(image(ft, y) for y in r)
    # Twist the block with column and row both numbered 0.
    t = tuple((v & ((1 << len(pi[0]))-1)) if j < len(li[0]) else 0
              for j, v in enumerate(m))
    e = len(r)
    finite = all(not dot(image(t, x), y) for x in ker(c) for y in ker(r))
    delta = rank(f) - rank(sp) - rank(s) + rank(m)
    assert delta >= 0

    def lifts(m0, m1, target, relations, a):
        # Coefficients of x(z) through order a-1, optionally f sigma x(0)=0.
        cols = []
        for j in range(a):
            for i, v in enumerate(m0):
                w = v << (target*j)
                if j+1 < a:
                    w ^= m1[i] << (target*(j+1))
                if j == 0 and relations:
                    w ^= relations[i] << (target*a)
                cols.append(w)
        return ker(cols)

    def pair(xs, ys):
        return rank(sum(dot(image(t, x >> (len(m)*(a-1))), y) << j
                        for j, y in enumerate(ys)) for x in xs)

    data = []
    for a in range(1, (rank(m)+1)//len(li) + 1):
        x = lifts(m, t, e, (), a)
        xa = lifts(m, t, e, s, a)
        y = lifts(tr(m, e), tr(t, e), len(c), (), a)
        ya = lifts(tr(m, e), tr(t, e), len(c), sp, a)
        ma, pa, qa, ta = pair(x,y), pair(xa,y), pair(x,ya), pair(xa,ya)
        ua = ma-pa-qa+ta
        assert ua >= 0
        data.append((ma, ta, ua))
    assert sum((len(li)*(i+1)-1)*ma for i,(ma, _, _) in enumerate(data)) <= rank(m)
    worst, balance = 0, 0
    for i, (_, ta, ua) in enumerate(data):
        balance += ta - (data[i-2][2] if i >= 2 else 0)
        worst = max(worst, balance if i == 0 else balance - delta)
    return (rank(f) + worst if finite else None), worst, data


def rowform(n, upper):
    return ker(tr(upper, n))


def brute_cost(n, f, li, pi):
    """Shortest sum by BFS over the actual allowed nonzero rank-one maps."""
    d, m = len(f), len(li)
    goal = sum(v << (j*n) for j,v in enumerate(f))
    edges = []
    for x in range(1,1<<d):
        inputs = [i for i, u in enumerate(li) if any(dot(x, w) for w in u)]
        for y in range(1,1<<n):
            if all(i == j or i == (j+1) % m or not any(dot(y,z) for z in u)
                   for i in inputs for j,u in enumerate(pi)):
                edges.append(sum(y << (j*n) for j in bits(x)))
    if reduce(goal, basis(edges)):
        return None
    seen = front = {0}
    count = 0
    while goal not in front:
        front = {p ^ e for p in front for e in edges} - seen
        seen = seen | front
        count += 1
    return count


def defect(a, b, c):
    return len(meet(a,basis(b+c))) - rank(meet(a,b)+meet(a,c))


def triples(n):
    subs = spaces(n)
    intervals = [(a,b) for a in subs for b in subs if contain(b,a)]
    choices = {t:[v for v in subs if contain(t[1],v) and contain(v,t[0])]
               for t in intervals}
    dtab = {p:defect(*p) for p in product(subs, repeat=3)}
    counts = {}
    for abc in combinations_with_replacement(intervals, 3):
        li, us = zip(*abc)
        pi = tuple(rowform(n, us[(j+2)%3]) for j in range(3))
        c, e, data = order_data(n, std(n), li, pi)
        true = min(dtab[z] for z in product(*(choices[t] for t in abc)))
        assert true == e, (abc,e,true,data)
        # For the identity the derivative criterion is the map on defects.
        finite = contain(basis(meet(us[0],us[1])+meet(us[0],us[2])),
                         meet(li[0],basis(li[1]+li[2])))
        assert c == (n+true if finite else None)
        counts[c] = counts.get(c,0)+1
    print('F2^%d identity, all triples modulo permutations: %d, by cost %s'
          % (n, sum(counts.values()), counts))


def general():
    rng = Random(21122026)
    count = failures = extra = 0
    for m in (3,4,5,6):
        for d,n in ((2,3),(3,2),(3,3),(3,4),(4,3)):
            for _ in range(200):
                li = tuple(rng.choice(spaces(d)) for _ in range(m))
                f = tuple(rng.randrange(1<<n) for _ in range(d))
                rows = []
                for j in range(m):
                    forced = basis(image(f,x) for i,u in enumerate(li)
                                   if i not in (j,(j+1)%m) for x in u)
                    w = rowform(n,forced)
                    extra_eqns = rng.choice(spaces(len(w))) if rng.randrange(2) else std(len(w))
                    rows.append(tuple(image(w,x) for x in extra_eqns))
                c, e, data = order_data(n, f, li, tuple(rows))
                true = brute_cost(n, f, li, rows)
                assert true == c, (n, f, li, rows, c, true, data)
                count += 1
                failures += c is None
                extra += c is not None and e > 0
    # Include changes of bases of the difference matrix with a redundant
    # input or output direction. All of these require an extra term.
    def random_basis(dim):
        a = ()
        while len(a) < dim:
            a = basis(a+(rng.randrange(1<<dim),))
        # Gaussian reduction above changes vectors. Apply elementary
        # column additions to obtain a general invertible list directly.
        a = list(a)
        for _ in range(4*dim):
            i,j = rng.sample(range(dim),2)
            a[i] ^= a[j]
        return tuple(a)
    for d,n,m in ((3,3,3),(4,3,3),(3,4,3),(4,4,4)):
        for _ in range(30):
            a,b = random_basis(d),random_basis(n)
            dual_a = tuple(next(u for u in range(1<<d) if image(tr(a,d),u)==1<<i)
                           for i in range(d))
            dual_b = tuple(next(u for u in range(1<<n) if image(tr(b,n),u)==1<<i)
                           for i in range(n))
            f = tuple(xor(b[i]^b[(i-1)%m] for i in range(m) if dot(dual_a[i],x))
                      for x in std(d))
            li = tuple((x,) for x in a[:m])
            rows = tuple((x,) for x in dual_b[:m])
            assert order_data(n,f,li,rows)[:2] == (m,1)
            assert brute_cost(n,f,li,rows) == m
            count += 1
            extra += 1
    print('General maps, 6-, 8-, 10-, 12-cycles: %d by rank-one BFS, %d infeasible, %d above ordinary rank'
          % (count, failures, extra))


def test_matrices():
    # The ordinary cyclic difference matrix has rank m-1 but requires m terms.
    for m in range(3,12):
        f = tuple((1<<i) ^ (1<<((i-1)%m)) for i in range(m))
        li = tuple((1<<i,) for i in range(m))
        assert order_data(m,f,li,li)[:2] == (m,1)
        if m <= 6:
            assert brute_cost(m,f,li,li) == m
    print('Difference matrices on 3 to 11 blocks, exact cost m (BFS through 6)')


def cycle_matrix(m, a):
    # y_j = x_j + x_{j+1} except that x_0 in the last equation is J_a x_0.
    return tuple((1 << (a*i+k)) ^ (1 << (a*((i-1)%m)+k))
                 ^ ((1 << (a*(m-1)+k-1)) if i == 0 and k else 0)
                 for i in range(m) for k in range(a))


def cancellation(m, a, b, pad=0):
    # B_a as the quotient of its column space by the kernel, F_b in
    # the extended column space. The discarded bit is the last pivot.
    ba, fb = cycle_matrix(m,a), cycle_matrix(m,b)
    p, q = m*a-1, m*b+1
    n = p + q + pad
    rel, = ker(ba)
    pivot = rel.bit_length()-1
    def proj(x):
        v = reduce(x,(rel,))
        return ((v >> (pivot+1)) << pivot) | (v & ((1<<pivot)-1))
    li = tuple(tuple(proj(1 << (a*i+j)) for j in range(a))
               + tuple(1 << (p+b*i+j) for j in range(b)) for i in range(m))
    top = 1 << (b-1)
    assert reduce(top,basis(fb))
    rows_b = tr(ba[:pivot]+ba[pivot+1:],m*a)
    rows_f = tuple(v << p for v in tr(fb+(top,),m*b))
    pi = tuple(rows_b[i*a:(i+1)*a]+rows_f[i*b:(i+1)*b] for i in range(m))
    c,e,data = order_data(n,std(n),li,pi)
    expect = int(a <= b+1 and pad == 0)
    assert c == n+expect and e == expect, (m,a,b,pad,c,e,data)
    if expect:
        if m == 3 and a+b <= 5:
            # Independent negative test. In a common basis take W spanned
            # by all basis vectors used by more than one column. Then
            # W inside the lower span equals the sum of W intersections
            # with its members. W can gain at most one further dimension.
            # H_X below must lie in the image of pi, and if it needs
            # the last dimension, that dimension comes from outside pi S.
            S = basis(sum(li, ()))
            op = tr(sum(pi, ()),n)
            im_pi = basis(op)
            im_s = basis(image(op,x) for x in S)
            def rowspan(X):
                return basis(image(op,x) & (((1<<(a+b))-1) << (j*(a+b)))
                             for x in X for j in range(m))
            options = []
            for i,space in enumerate(li):
                must = meet(space,basis(sum(li[:i]+li[i+1:],())))
                choices = []
                for u in spaces(a+b):
                    block = basis(image(space,x) for x in u)
                    if contain(block,must) and contain(im_pi,rowspan(block)):
                        choices.append(block)
                options.append(choices)
            assert all(options)
            for pick in product(*options):
                X = basis(sum(pick,()))
                if any(len(meet(X,y)) != len(z) for y,z in zip(li,pick)):
                    continue
                H = rowspan(X)
                gap = len(H)-rank(image(op,x) for x in X)
                assert gap>1 or gap==1 and contain(im_s,H), (pick,gap)
        return
    if a >= b+2:
        # For each column embed the span of the b+1 iterates of v_b+N^{a-b-1}v_a.
        z = tuple(x[0] for x in li)
        w = basis(z+tuple(x[b-j] ^ x[a+b-1-j] for x in li for j in range(b)))
        # The cokernel direction of the short chain is lifted by the extra axis
        # in F_b, corrected by the long component in the same edge row.
        all_rows = sum(pi,())
        op = tr(all_rows,n)
        y0 = (1 << a+b-1) ^ (1 << b)
        u = next(x for x in ker(op+(y0,)) if x >> n)
        w = basis(w+(u ^ (1<<n),))
    else:
        # Use one common direction outside the lower span to lift the
        # last missing row direction of the longer chain.
        w = basis(x[0] for x in li)
        op = tr(sum(pi,()),n)
        u = next(x for x in ker(op+(1,)) if x >> n)
        w = basis(w+(u ^ (1<<n) ^ (1<<(n-1)),))
    # Recover a simultaneous basis from the proposed W, check every condition.
    inter = tuple(meet(x,w) for x in li)
    others = sum((tuple(independent(x,t)) for x,t in zip(li,inter)),())
    assert rank(w+others)==len(w)+len(others)
    shared = ()
    for j in range(m):
        zero_elsewhere = rowform(n, sum((pi[i] for i in range(m) if i!=j), ()))
        shared += tuple(independent(meet(w,zero_elsewhere),shared))
    assert len(shared) == len(w)
    full = basis(w+others)
    out = shared + others + tuple(independent(std(n),full))
    assert len(out)==rank(out)==n
    for i,u in enumerate(li):
        keep = basis(x for x in out if all(not dot(x,y)
                       for j in range(m) if i not in (j,(j+1)%m) for y in pi[j]))
        assert contain(keep, u)


def chain_tests():
    count = built = 0
    for m in (3,4,5):
        for a,b in product(range(2,7),range(1,6)):
            for pad in (0,1):
                cancellation(m,a,b,pad)
                count += 1
                built += a>=b+2 or pad==1
    print('Two-chain comparisons: %d. Constructed and checked %d simultaneous bases.' % (count,built))
    print('Independent search refutes a common basis for m=3, (a,b)=(2,1),(2,2),(2,3),(3,2).')


if __name__ == '__main__':
    triples(2)
    triples(3)
    general()
    test_matrices()
    chain_tests()
