"""Exhaustive checks for the three sections on common reconstruction laws.

Uses integer counts only. No LP solver or third-party package is needed.
The graph checks exercise the saturation and rotation steps in the proofs.
"""
from itertools import combinations, product
from collections import Counter


def chain_score(pairs, here, lo, hi):
    """All interval pairs ending at or below here, by the last nontrivial pair."""
    vals = [0]
    for i, j in pairs:
        if j > here or i == j:
            continue
        for q in range(len(lo[0])):
            vals.append(chain_score(pairs, i, lo, hi) + lo[i][q] - hi[j][q])
    return max(vals)


def grid_laws():
    # Chain with three points. Each slot answers both questions at all points.
    d, n, r, h = 3, 3, 2, 1
    shape = n * r
    slots = []
    for a in product(range(2), repeat=shape):
        falls = sum(any(a[i*r+j] > a[(i+1)*r+j] for j in range(r)) for i in range(n-1))
        if falls <= h:
            slots.append(a)
    feasible = {(0,) * shape}
    for _ in range(d):
        feasible = {tuple(a + b for a, b in zip(x, y)) for x in feasible for y in slots}
    pairs = list(combinations(range(n), 2))
    checked = 0
    for table in product(range(d+1), repeat=shape):
        z = [table[i*r:(i+1)*r] for i in range(n)]
        A = [chain_score(pairs, x, z, z) for x in range(n)]
        assert (max(A) <= h*d) == (table in feasible)
        if max(A) > h*d:
            continue
        B = [[max(A[x]+z[x][j] for x in range(y+1)) for j in range(r)] for y in range(n)]
        law = [tuple((B[x][j]+s)//d-(A[x]+s)//d for x in range(n) for j in range(r))
               for s in range(d)]
        assert all(g in slots for g in law)
        assert tuple(map(sum, zip(*law))) == table
        checked += 1
    print(f'Grid with shared falls: {checked} feasible out of {(d+1)**shape} exact tables.')
    # Arbitrary interval endpoints, d = 2, two coordinates, three observations.
    d = 2
    base = {tuple(a+b for a, b in zip(x, y)) for x in slots for y in slots}
    intervals = [(a,b) for a in range(d+1) for b in range(a,d+1)]
    checked = accepted = 0
    for data in product(intervals, repeat=shape):
        L = [tuple(data[i*r+j][0] for j in range(r)) for i in range(n)]
        U = [tuple(data[i*r+j][1] for j in range(r)) for i in range(n)]
        A = [chain_score(pairs,x,L,U) for x in range(n)]
        ok = any(q in base for q in product(*(range(lo, hi+1) for lo, hi in data)))
        assert (max(A) <= h*d) == ok
        if ok:
            B = [[max(A[x]+L[x][j] for x in range(y+1)) for j in range(r)] for y in range(n)]
            law = [tuple((B[x][j]+s)//d-(A[x]+s)//d for x in range(n) for j in range(r))
                   for s in range(d)]
            assert all(g in slots for g in law)
            assert all(lo <= z <= hi for z,(lo,hi) in zip(map(sum,zip(*law)),data))
        checked += 1
        accepted += ok
    print(f'Grid intervals: {accepted} feasible out of {checked} specifications.')


def height_three():
    # Every simple graph on four vertices, with two successive subdivisions.
    pairs = list(combinations(range(4),2))
    for flag in product(range(2),repeat=len(pairs)):
        old = [edge for edge,b in zip(pairs,flag) if b]
        labels = [3]*4
        first = []
        for a,b in old:
            x = len(labels)
            labels.extend((1,2))
            first.extend(((a,x),(x,x+1),(x+1,b)))
        second = set()
        lt = set()
        for a,b in first:
            if labels[a]==3:
                a,b = b,a
            x,y = len(labels),len(labels)+1
            labels.extend((3-labels[a],labels[a]))
            lt.update(((a,x),(x,y),(a,y),(b,y)))
            second.update(((a,x),(x,y),(b,y)))
        assert second == {(i,j) for i,j in lt if labels[i]&~labels[j]}
        assert all((i,k) in lt for i,j in lt for h,k in lt if j==h)
        assert all(sum(j==v for i,j in lt) <= 3 for v in range(len(labels)))
    print('Height-three orders: all 64 labelled graphs on four vertices.')


def paths():
    universe = set(range(6))
    D, P, Q = {0,1}, {2,3,4}, {3,4,5}
    checked = 0
    for length in range(3,104,2):
        for u in range(1,length):
            sets = [D] + [set() for _ in range(length-1)] + [D]
            for i in range(1,u):
                sets[i] = P if i%2 else universe-P
            for i in range(length-1,u,-1):
                sets[i] = Q if (length-i)%2 else universe-Q
            free = universe - sets[u-1] - sets[u+1]
            assert free
            sets[u] = {min(free)}
            assert all(not a&b for a,b in zip(sets,sets[1:]))
            assert sum(3-len(s) for s in sets[1:-1])==2
            checked += 1
    print(f'Concentrated deficit on six slots: {checked} choices of missing interior point.')


def near_half():
    checked = 0
    for k in range(2,33):
        l = 2*k+1
        allpos = set(range(l))
        S = [{(t+2*i)%l for i in range(k)} for t in range(l)]
        extra = [s | {(x+2)%l for x in s} for s in S]
        for t,s in enumerate(S):
            assert {v for v,w in enumerate(S) if not s&w} == {(t+1)%l,(t-1)%l}
        for direction in [-1,1]:
            # Recorded rows are marker incidences for all positions and both answers.
            hits = Counter()
            anchor = []
            for t in range(l):
                one,zero = t,(t+2*direction)%l
                S1,S0 = extra[one],extra[zero]
                assert len(S1-S0)==len(S0-S1)==1
                if 0 in S1-S0:
                    anchor.append(t)
                for bit in [0,1]:
                    B = S1 if bit else S0
                    assignments = [allpos-(B|R) for R in [S0,S1]]
                    assert list(map(len,assignments))==[k-bit,k-1+bit]
                    for a,choices in enumerate(assignments):
                        for j in choices:
                            hits[bit,a,j]+=1
                    if t in anchor:
                        assert (0 in assignments[0]) == (bit==0)
                    checked += 1
            assert len(anchor)==1
            assert all(hits[b,a,j]==k-int(a!=b)
                       for b,a,j in product([0,1],[0,1],range(l)))
        # The palette of three colours is exactly the length-two reach set.
        assert {(2+a+b)%l for a,b in product([-1,1],repeat=2)} == {0,2,4}
        assert {(-l+2+2*i)%l for i in range(l-1)}==allpos-{0}
    print(f'Near-half recovery: {checked} phase, orientation and bit choices.')


def masks():
    checked = 0
    for h in range(1,9):
        for k in range(h+1):
            for keep in combinations(range(h),k):
                levels = keep+(h,)
                answers = []
                for w,c in product(range(h+1),range(2)):
                    v = sum(x<w for x in keep)
                    g = c if w in levels else 0
                    assert all((v+g>j)==(v>j or w+c>levels[j]) for j in range(k+1))
                    answers.append(v+g)
                    checked += 1
                assert answers==sorted(answers)
    print(f'Level masks and positive rank cuts: {checked} choices.')


def rounding():
    checked = 0
    for A, a, b, j, f in product(range(36),range(1,10),range(9),range(12),range(2)):
        if b>=a:
            continue
        d = a-b
        for B in range(A+(a if f else 0),A+(10 if f else b+1)):
            assert (A//d+f>j) == (A>=(j+1)*d or A>=j*d and B>=j*d+a)
            checked += 1
    print(f'Margin rounding: {checked} valid integer configurations.')


if __name__ == "__main__":
    grid_laws()
    height_three()
    paths()
    near_half()
    masks()
    rounding()

