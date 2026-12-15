"""Finite audits of The cost of finding a biased parity. Python 3.10+."""
from collections import Counter
from functools import cache
from itertools import combinations, product
import random

def bit(x, i):
    return x >> i & 1

def dot(x, y):
    return (x & y).bit_count() & 1

def pairwise():
    """Directly evaluate all 32 inputs, including the ordering of the outputs."""
    multiplicity = Counter()
    for a,b,c,d,e in product(range(2), repeat=5):
        outputs = (a*c+d, a*c+b*d+e+d*e, b*c+d+b*d+e+a*e,
                   b*c+a*d+b*d+a*e+d*e, d+a*d+b*d+e+d*e)
        y = sum((z % 2) << i for i,z in enumerate(outputs))
        multiplicity[y] += 1
    expected = Counter({0:5, 3:1, 12:1, 15:1})
    for i in range(4):
        expected[15 ^ (1 << i)] = 2
    for i in range(16):
        if i.bit_count() == 2:
            expected[16 + i] = 3 - int(i in (3,12))
    assert multiplicity == expected
    bs = [sum((-1)**dot(y,i)*n for y,n in multiplicity.items()) for i in range(32)]
    assert all(bs[i] == 0 for i in range(1,32) if i.bit_count() <= 2)
    # Triple identity with all denominators cleared.
    lhs = sum(n*(n-1)*(n-2)//6 for n in multiplicity.values())
    rhs = sum(bs[i]*bs[j]*bs[k] for i,j,k in combinations(range(1,32),3)
              if i ^ j ^ k == 0)
    assert lhs*32**2 == rhs
    print("Quadratic five-bit map. Maximum fibre", max(multiplicity.values()),
          "  unordered equal-output triples", lhs)

def nullity(rows):
    pivots = {}
    for row in rows:
        while row:
            k = row.bit_length()
            if k not in pivots:
                pivots[k] = row
                break
            row ^= pivots[k]
    return len(rows) - len(pivots)

def compile_tests(num_pairs, one, pad=0):
    """Construct rows of B as predecessor lists.

    Literals use signed one-based indices. Each term (i, condition) in
    predecessor lists stands for wire i weighted by a literal or by 1
    if condition is zero. Wire indices are zero-based.
    """
    ns = 2*num_pairs
    one = one + [(i,i+num_pairs) for i in range(1,num_pairs+1)]
    ordinary = [cl for c in one for cl in [c]+[(-a,-b) for a,b in combinations(c,2)]]
    flags = []
    uses = {i:[] for i in range(-ns,ns+1)}
    n = ns
    for clause in ordinary:
        fs = []
        for x in clause:
            n += 1
            fs.append(n)
            uses[x].append(n)
        flags.append(fs)
    wires = [[]]
    def wire(*terms):
        wires.append(terms)
        return len(wires)-1
    def copy(i):
        return wire((i,0))
    def split(i,k):
        if k == 1:
            return [copy(i)]
        return [copy(i)] + split(copy(i),k-1)
    h = copy(0)
    recover = {}
    for clause in flags:
        terms = []
        for f,i in zip(clause,split(h,len(clause))):
            recover[f] = wire((i,f))
            terms.append(recover[f])
        h = terms[0]
        for other in terms[1:]:
            h = wire((h,0),(other,0))
    for x in range(1,ns+1):
        branches = []
        for literal,source in zip((x,-x),split(h,2)):
            d = wire((source,-literal))
            if literal < 0:
                recover[x] = d
            for f in uses[literal]:
                d = wire((d,-f))
            branches.append(d)
        h = wire(*[(i,0) for i in branches])
    h = copy(h)
    ell = len(wires)-1
    # New wire numbers 1,...,ell are the c_i. Wire x_i has three companions.
    rows = [[]]+[[(i,0)] for i in range(ell)]
    def copied(i):
        return ell+4*(i-1)+2 if i else 0
    for i,terms in enumerate(wires[1:],1):
        w = len(rows)
        rows.extend([[(copied(j),f) for j,f in terms],[(w,0)],
                     [(i,0),(w,0)],[(w+2,0)]])
    last = copied(h)
    for _ in range(pad):
        rows.append([(last,0)])
        last = len(rows)-1
    rows[0] = [(last,0)]
    m = len(rows)
    assert m == 1 + 5*ell + pad
    reads = [1]*m
    occurs = [1]*n
    for row in rows:
        assert 1+len(row) <= 3
        for i,f in row:
            reads[i] += 1 + int(f!=0)
            if f:
                occurs[abs(f)-1] += 1
    assert max(reads+occurs) <= 3
    W = 1+3*ell+pad
    D = num_pairs+len(flags)
    def value(u,f):
        return int(f == 0) if not f else bit(u,abs(f)-1) ^ (f<0)
    def check(u,expected):
        mat = []
        y = 1
        for i,row in enumerate(rows):
            v = 1<<i
            for j,f in row:
                if value(u,f):
                    v ^= 1 << j
            mat.append(v)
            if i:
                y |= dot(v,y)<<i
        assert nullity(mat) == int(expected)
        assert bool(dot(mat[0],y)) != bool(expected)
        if expected:
            assert all(dot(row,y)==0 for row in mat)
            assert y.bit_count()==W and u.bit_count()==D
            assert all(bit(y,copied(recover[i+1]))==bit(u,i) for i in range(n))
    # Enumerate all selector settings and all admissible flags, independently
    # from the cycle equations.
    good = set()
    for z in range(1<<ns):
        choices = [[f for f,l in zip(fs,c) if value(z,l)] for fs,c in zip(flags,ordinary)]
        for selected in product(*choices):
            good.add(z + sum(1<<(f-1) for f in selected))
    for u in good:
        check(u,True)
    if n <= 12:
        rejected = set(range(1<<n)) - good
    else:
        rng = random.Random(20261213)
        rejected = ({u^(1<<i) for u in good for i in range(n)}
                    | {rng.randrange(1<<n) for _ in range(128)}) - good
    for u in sorted(rejected):
        check(u,False)
    print("Cycle (selectors and flags, wires, kernel weight, input weight)",
          (n,m,W,D),"  singular",len(good),"  nonsingular checked",len(rejected))
    return good

def circuit():
    # Accept one bit, require a bit and its negation, require AND or NAND.
    assert len(compile_tests(1,[(1,)])) == 1
    assert not compile_tests(1,[(1,),(-1,)],7)
    gate = [(-1,3,4),(-2,3,5),(4,5,6)]
    for out in (3,-3):
        good = compile_tests(6,gate+[(out,)],11)
        assert Counter(u&3 for u in good) == {x:8 for x in range(4) if (x==3)==(out==3)}

def adaptive():
    """Exhaust hidden labels, queries and strategies on a small cube.

    a=1, b=2, p=1 and d0=0. Label j encodes x=j//2 and t=j%2.
    Five bits per form, in order u,z0,z1,V,w. All subsets of up to
    r distinct nonzero forms give the same choices as all rank-r queries,
    allowing lower ranks. Use bias of every character of the reply.
    """
    responses = {}
    for j in range(8):
        outputs = [u+2*z+8*v+16*(dot(j//2,z) ^ (u*v) ^ (j&1))
                   for u,z,v in product(range(2),range(4),range(2))]
        responses[j] = [sum((-1)**dot(row,m) for row in outputs) for m in range(32)]
    scenarios = set()
    for s in range(3):
        for Z in product(range(4),repeat=s):
            for j in range(8):
                labels = sum(1<<i for i in range(8)
                             if all(dot(i//2,z) ^ (i&1) == dot(j//2,z) ^ (j&1) for z in Z))
                scenarios.add(labels)
    choices = set()
    audits = 0
    for r in range(4):
        for forms in combinations(range(1,32),r):
            span = [0]
            for m in forms:
                span += [x^m for x in span]
            parts = Counter()
            for j in range(8):
                parts[tuple(responses[j][x] for x in span)] += 1<<j
            choices.add(tuple(sorted(parts.values())))
        @cache
        def solve(labels,q):
            if q==0:
                return max((labels&0x55).bit_count(),(labels&0xaa).bit_count())
            return max(sum(solve(labels&part,q-1) for part in split) for split in choices)
        for labels in scenarios:
            n0,n1 = (labels&0x55).bit_count(),(labels&0xaa).bit_count()
            assert n0==n1 or min(n0,n1)==0
            for q in range(3):
                expected = min(n0+n1,max(n0,n1)+q*((1<<r)//2))
                assert solve(labels,q)==expected
                audits += 1
    print("Adaptive optima checked",audits,"  distinct posteriors",len(scenarios))

def search_check():
    """Compare marked-component search with a full Walsh transform.

    Truth tables here are global, so support can be obtained by bit flips.
    Search enumerates every input at a leaf, testing the pruning separately
    from the speedup of evaluating on only the surviving variables.
    """
    count = 0
    def test(values):
        nonlocal count
        size = len(values)
        n = size.bit_length()-1
        full = size - 1
        assert size == 1<<n and all(0 <= y <= full for y in values)
        walsh = [0]*size
        for y in values:
            walsh[y] += 1
        for i in range(n):
            b = 1<<i
            for y in range(size):
                if not y&b:
                    a,d = walsh[y],walsh[y|b]
                    walsh[y],walsh[y|b] = a+d,a-d
        target = {s:walsh[s] for s in range(1,size) if walsh[s]}
        def support(mask):
            return {i for i in range(n) if any(
                dot(mask,y ^ values[x^(1<<i)]) for x,y in enumerate(values))}
        R = support(full)
        tab = [support(1<<i) for i in range(n)]
        marked = {i for i in range(n) if tab[i]&R}
        adj = [{j for j in range(n) if i!=j and tab[i]&tab[j]} for i in range(n)]
        cmin = n-min((s.bit_count() for s in target),default=n)
        for c in range(cmin,(n+1)//2):
            result = {}
            def visit(pending,processed,T):
                if not pending:
                    s = full ^ T
                    v = sum((-1)**dot(s,y) for y in values)
                    if v:
                        assert s not in result
                        result[s] = v
                    return
                i = min(pending)
                rest,done = pending-{i},processed|{i}
                visit(rest,done,T)
                if T.bit_count() < c:
                    visit(rest|(adj[i]-done),done,T|(1<<i))
            visit(marked,set(),0)
            assert result == target
            count += 1
    for values in product(range(4),repeat=4):
        test(values)
    for rows in product(range(8),repeat=3):
        test([sum(dot(x,r)<<i for i,r in enumerate(rows)) for x in range(8)])
    for n in range(5,10):
        # The selected outputs telescope around a cycle. The last c
        # outputs form a path whose interior need not meet any marks.
        c = (n-1)//2
        a = n-c
        for quadratic in [False,True]:
            values = []
            for x in range(1<<n):
                if quadratic:
                    x ^= bit(x,1)*bit(x,2)
                y = sum((bit(x,i)^bit(x,(i+1)%a))<<i for i in range(a))
                y += sum((bit(x,i)^bit(x,i-1))<<i for i in range(a,n))
                values.append(y)
            test(values)
    print('Marked-component searches compared with full Walsh tables',count)

def weight_check():
    """Enumerate a small rank-one-loss example independently of the compiler."""
    from fractions import Fraction
    # B = [[1+u0,u0],[u1,1+u1]]. Exactly 01 and 10 are singular.
    # The two nonzero kernel vectors are the two coordinate vectors.
    counts = Counter()
    for u0,u1,v0,v1 in product(range(2),repeat=4):
        y0 = ((1-u0)*v0+u1*v1)%2
        y1 = (u0*v0+(1-u1)*v1)%2
        counts[u0+u1+y0+y1] += 1
    tests = list(map(Fraction,[-3,-1,0,1,2]))+[Fraction(1,2),Fraction(-1,3)]
    for t in tests:
        a,b = (1+t)/2,(1-t)/2
        assert sum(n*t**w for w,n in counts.items())/16 == a**4+t*a*b/2
    print('Rational evaluation points checked',len(tests))

if __name__=="__main__":
    pairwise()
    circuit()
    adaptive()
    search_check()
    weight_check()
