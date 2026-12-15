"""Finite tests for Section 5 of How far can a greedy packing drift?

Python standard library only. Residue intersections are computed exactly
without traversing exponentially long joint periods.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations, combinations_with_replacement
from math import gcd, isqrt, prod


def primes(lower):
    x = lower
    while True:
        x += 1
        if all(x % j for j in range(2, isqrt(x)+1)):
            yield x


def crt(residues):
    a, m = 0, 1
    for p, b in residues.items():
        a += m*((b-a)*pow(m, -1, p) % p)
        m *= p
    assert 0 <= a < m and all(a % p == b for p,b in residues.items())
    return a, m


def logic(clauses):
    # One existential variable (1) and one challenge variable (2).
    label = [0,1,-1]
    groups = [[0],[1,2]]
    pairs = [(1,2)]
    for clause in clauses:
        groups.append([])
        for literal in clause:
            i = len(label)
            label += [literal, literal]
            groups[-1].extend((i,i+1))
            pairs.append((i,i+1))
    n = len(label)
    group = {i:j for j,g in enumerate(groups) for i in g}
    ps = primes(4*n)
    private = [next(ps) for _ in label]
    residues = [{p:1} for p in private]
    for i,j in combinations(range(n),2):
        if group[i] == group[j]:
            clash = (i,j) not in pairs
        else:
            clash = label[i] == -label[j]
        if clash:
            p = next(ps)
            residues[i][p], residues[j][p] = 0, 1
    tested = 0
    for x in [1,-1]:
        models = [y for y in [2,-2] if all(any(l in (x,y) for l in c) for c in clauses)]
        # Vary which twin has the reference parity independently.
        for order in product([0,1], repeat=len(pairs)-1):
            residues[0][2] = 0
            for (i,j), bit in zip(pairs, (int(x < 0),)+order):
                residues[i][2], residues[j][2] = bit, 1-bit
            clocks = [crt(r) for r in residues]

            def compatible(i,j):
                a,m = clocks[i]
                b,n = clocks[j]
                return (a-b) % gcd(m,n) == 0

            assert all(not compatible(i,j) for g in groups for i,j in combinations(g,2))
            common = [s for s in product(*groups)
                      if all(compatible(i,j) for i,j in combinations(s,2))]
            assert bool(models) == bool(common)
            # Neither the private residues nor the conflict-prime choices
            # can prevent this simultaneous meeting of nonconflicting options.
            for selection in common:
                assert all(gcd(clocks[i][1], clocks[j][1]) == 2
                           for i,j in combinations(selection,2))
            tested += 1
    return tested


def forest(n, edges):
    parent = list(range(n))
    def root(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    for u,v in edges:
        a,b = root(u),root(v)
        if a == b:
            return False
        parent[a] = b
    return True


def plane(n, edges, boundaries):
    # Read a rotation system from the oriented local-cycle boundaries.
    # At a degree-three vertex the third edge lies outside the local face.
    neighbours = {v:[] for v in range(n)}
    for i,j in edges:
        neighbours[i].append(j)
        neighbours[j].append(i)
    for cycle in boundaries:
        for a,b,c in zip(cycle[-1:]+cycle, cycle, cycle[1:]+cycle[:1]):
            neighbours[b] = [a,c]+list(set(neighbours[b])-{a,c})
    step = {(u,v):(v,w) for v,ng in neighbours.items()
            for u,w in zip(ng,ng[1:]+ng[:1])}
    remaining = set(step)
    faces = 0
    while remaining:
        pair = start = next(iter(remaining))
        faces += 1
        while True:
            remaining.remove(pair)
            pair = step[pair]
            if pair == start:
                break
    assert n-len(edges)+faces == 2


def wheel(m):
    k = len(m)
    assert k % 2 == 1 and m[0] == 1
    col = []
    def vertex(color):
        col.append(color)
        return len(col)-1
    def extend(path, color=None):
        if col[path[-1]] == color:
            path.append(vertex(1-col[path[-1]]))
        path.append(vertex(1-col[path[-1]]))
        return path[-1]
    def edges(path):
        return list(zip(path,path[1:]))

    central = [vertex(0)]
    u,v,spoke,P,branches,closed,assigned,bypass = [],[],[],[],[],[],[],[]
    outer,inner = [],[]
    links = []
    for i,size in enumerate(m):
        u.append(central[-1])
        v.append(extend(central))
        branch = [u[i]]
        for _ in range(size):
            extend(branch)
        spoke.append(edges(branch))
        path = [branch[-1]]
        inner.append([extend(path,1) for _ in range(m[i-1])][::-1])
        outer.append([extend(path,0) for _ in range(size)])
        extend(path, 1-col[v[i]])
        P.append(edges(path))
        bypass.append((path[-1],v[i]))
        assigned.append(P[i]+[(u[i],v[i])])
        closed.append(branch+path[1:]+[v[i]])
        branches.append(set(closed[-1]))
        if i != k-1:
            link = [v[i]]
            for _ in range(4 if i == 0 else 1):
                extend(link)
            branches[i].update(link[1:-1])
            central.extend(link[1:])
            links.extend(edges(link))
    bypass.append((v[-1],spoke[0][-1][1]))
    assigned.append(links)
    rim = [list(zip(outer[i],inner[(i+1)%k])) for i in range(k)]
    corners = set(sum(assigned, []))
    B = corners | set(sum(spoke, []))
    G = B | set(bypass) | set(sum(rim, []))
    n = len(col)
    assert len(B) == n-1 and forest(n,B)
    assert len({frozenset(e) for e in G}) == len(G)
    assert max(Counter(v for e in G for v in e).values()) == 3
    assert all(col[a] != col[b] for a,b in G)
    plane(n, G, closed)
    bags = [branches[0] | branches[i] | branches[(i+1)%k] for i in range(k)]
    assert all(any({u,v} <= bag for bag in bags) for u,v in G)
    for vertex_id in range(n):
        indices = [i for i,bag in enumerate(bags) if vertex_id in bag]
        assert indices == list(range(min(indices),max(indices)+1))
    assert max(map(len,bags)) <= 105
    count = 0
    def tree(edges):
        nonlocal count
        assert len(edges) == n-1 and forest(n,edges)
        count += 1

    # Test every legal choice and every allowed single bypass exchange.
    for js in product(*(range(-1,a) for a in m)):
        active = {rim[i][j] for i,j in enumerate(js) if j != -1}
        if -1 not in js:
            assert not forest(n, corners | active)
            continue
        assert forest(n, corners | active)
        removed = {spoke[i][j] for i,j in enumerate(js) if j != -1}
        chosen = (B-removed) | active
        tree(chosen)
        for i,b in enumerate(bypass):
            if js[i%k] == -1:
                for g in assigned[i]:
                    tree((chosen-{g})|{b})
    for group in rim:
        for x,y in combinations(group,2):
            assert not forest(n,corners | {x,y})

    # Check the positive exchange certificate on a rational example.
    N = sum(m)
    ps = primes(4*N)
    private = {e:next(ps) for e in sum(rim, [])}
    Q = next(primes(max(max(private.values()),len(corners),4*(k+1))))
    loads, deficits = {}, {}
    mass = defaultdict(F)
    for i,group in enumerate(rim):
        for e,f in zip(group,spoke[i]):
            loads[e] = deficits[f] = F(1,2*private[e])
        total = sum(loads[e] for e in group)
        for e,f in product(group,spoke[i]):
            mass[e,f] = loads[e]*deficits[f]/total
    for i,b in enumerate(bypass):
        loads[b] = F(1,Q*prod(private[e] for e in rim[i%k]))
        for g in assigned[i]:
            deficits[g] = mass[b,g] = loads[b]/len(assigned[i])
    delta = min(mass.values())/10
    for i in range(k):
        mass[rim[i][0],spoke[i][0]] -= delta
        mass[rim[i][0],spoke[(i+1)%k][0]] += delta
    for i,b in enumerate(bypass):
        e,f,g = rim[i%k][0],spoke[i%k][0],assigned[i][0]
        mass[e,f] -= delta
        mass[b,g] -= delta
        mass[e,g] += delta
        mass[b,f] += delta
    assert min(mass.values()) > 0 and sum(mass.values()) < 1
    adjacency = defaultdict(set)
    for e,f in mass:
        tree((B-{f})|{e})
        adjacency[e].add(f)
        adjacency[f].add(e)
    for e in G-B:
        assert sum(mass[e,f] for f in adjacency[e]) == loads[e]
    for f in B:
        assert sum(mass[e,f] for e in adjacency[f]) == deficits[f]
    reached = set()
    stack = [bypass[0]]
    while stack:
        a = stack.pop()
        if a not in reached:
            reached.add(a)
            stack.extend(adjacency[a]-reached)
    assert reached == G
    return count


def padding(d):
    # A single edge is replaced by paths of lengths 3 and d-2.
    # Join the terminals externally by a second length-three path.
    n = d+3
    def path(v):
        return list(zip(v,v[1:]))
    P = path([0,2,3,1])
    Q = path([0]+list(range(4,d+1))+[1])
    ext = path([0,d+1,d+2,1])
    assert len(Q) == d-2
    seen = Counter()
    def tested(omitted, mass):
        for edge in omitted:
            seen[edge] += mass
        edges = set(P+Q+ext)-set(omitted)
        if len(omitted) == 1:
            edges.remove(ext[0])
        assert len(edges) == n-1 and forest(n,edges)
    for i,j in product(P,Q):
        tested([i,j], F(1,d*len(P)*len(Q)))
    for choices in [P,Q]:
        for i in choices:
            tested([i], F(len(choices)-1,d*len(choices)))
    assert set(seen.values()) == {F(1,d)}
    for overlap in range(d):
        days = [overlap]+[i for i in range(d) if i != overlap]
        residues = dict(zip(P,days[:3]))
        residues.update(zip(Q,[overlap]+days[3:]))
        assert len(residues) == d+1
        counts = Counter(residues.values())
        assert set(counts) == set(range(d)) and counts[overlap] == 2
        assert residues[P[0]] == residues[Q[0]] == overlap


if __name__ == "__main__":
    literals = [-2,-1,1,2]
    cs = [(l,) for l in literals]+list(combinations(literals,2))
    instances = [c for size in (2,3) for c in combinations_with_replacement(cs,size)
                 if max(Counter(abs(l) for clause in c for l in clause).values()) <= 3]
    print(len(instances), "CNFs with one variable of each kind")
    print(sum(map(logic,instances)), "phase choices compared with direct truth tables")
    sizes = [(1,2,2),(1,4,6),(1,6,6),(1,2,2,4,2),(1,2,4,4,2),(1,6,2,4,2)]
    print(len(sizes), "expanded wheels checked for planarity, degree, two-colouring and pathwidth")
    print(sum(map(wheel,sizes)), "spanning trees checked including all possible legal bypasses")
    odds = range(5,42,2)
    for d in odds:
        padding(d)
    print(len(odds), "odd denominators checked for cycle substitution and its weighted support")
