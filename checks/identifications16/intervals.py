"""Exact finite checks for prescribed loads in How far can a greedy packing drift?

Pure Python, no graph library. All cyclic schedules are checked through one
joint period. The support test also runs for infeasible pinwheel data.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, lcm


def classes(periods):
    for r in product(*map(range, periods)):
        if all((r[i]-r[j]) % gcd(periods[i], periods[j])
               for i, j in combinations(range(len(r)), 2)):
            yield r


def example(d):
    n, D = len(d), max(d)
    L = 4*D*D + 1 + n % 2
    T, q, h = 2*L, 2*L+2, n+L-4
    z = n+2
    # Two outer cycles and a path of length h. Rung zero is special.
    sides = [[(s+j, s+(j+1) % q) for j in range(q)] for s in [0, q]]
    path = [z] + list(range(2*q, 2*q+h-1)) + [q+z]
    f = list(zip(path, path[1:]))
    e = [(j, q+j) for j in [0] + list(range(2, n+2))]
    rail = set(sides[0]+sides[1]+f)
    edges = rail | set(e)
    vertices = 2*q+h-1
    degree = Counter(v for edge in edges for v in edge)
    colors = [j % 2 for j in range(q)] + [1-j % 2 for j in range(q)]
    colors.extend((z+j) % 2 for j in range(1, h))
    assert len(edges) == 2*q+h+n+1 and len(degree) == vertices
    assert max(degree.values()) == 3 and all(colors[i] != colors[j] for i, j in edges)
    assert 2*D <= T < vertices and F(4, T) < F(1, 2*D*D)
    assert all(1 <= i <= D for i in d) and sum(F(1,i) for i in d) <= 1

    checks = 0
    def tree(removed, used):
        nonlocal checks
        checks += 1
        chosen = (rail-set(removed)) | set(used)
        assert len(chosen) == vertices-1
        parent = list(range(vertices))
        def root(i):
            while parent[i] != i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i
        for u, v in chosen:
            a, b = root(u), root(v)
            assert a != b
            parent[a] = b

    # Probability masses for interiority.
    pm = [F(1, 2*a) for a in d]
    r_mass = [F(1,2)-F(4,T)] + pm
    f_mass = pm + [F(1,T)]*(L-4)
    assert min(r_mass+f_mass) > 0 and sum(r_mass) == sum(f_mass)
    assert 1-sum(r_mass)-F(4,T) == F(1,2)-sum(pm) >= 0
    normal = [F(1,T)-F(2,T*(z if j < z else q-z)) for j in range(q)]
    assert min(normal)>0 and sum(normal) == 1-F(2,T)
    # A connected system of exchange pairs in the support.
    cuts = [side[0] for side in sides]
    tree(cuts, [])
    for i, side in enumerate(sides):
        for cut in side[1:]:
            tree([cuts[1-i], cut], [])
        tree(cuts+[side[-1]], [e[0]])
        tree(cuts+[side[-1], f[0]], [e[0], e[1]])
    for rung in e:
        for edge in f:
            tree(cuts+[edge], [rung])
    interior = checks

    # Compare all transformed disjoint rung residues with both choices
    # of parity for the special rung.
    solutions = list(classes(d))
    transformed = list(classes([2]+[2*a for a in d]))
    assert len(transformed) == 2*len(solutions)
    if not solutions:
        return interior, 0, 0
    r = solutions[0]
    # Give each edge the pair (period, exceptional residue). Rungs occur
    # on their exceptional residues, every other edge is omitted there.
    phase = {e[0]:(2,0)}
    for i in range(n):
        phase[e[i+1]] = phase[f[i]] = (2*d[i], 2*r[i]+1)
    phase.update({x:(T,8+2*i) for i,x in enumerate(f[n:])})
    for s, side in enumerate(sides):
        for j in (0, 1):
            phase[side[j]] = phase[side[-1-j]] = (T,4*s+2*j)
        other = [t for t in range(T) if t not in (4*s,4*s+2)]
        phase.update({x:(T,t) for x,t in zip(side[2:-2], other)})
    assert set(phase) == edges
    assert all(0 <= t < a for a,t in phase.values())
    # One exceptional residue exactly certifies rounding at every length.
    period = lcm(T, *(2*a for a in d))
    seen = set()
    for day in range(period):
        removed = tuple(x for x,(a,t) in phase.items() if day % a == t and x in rail)
        used = tuple(x for x in e if day % phase[x][0] == phase[x][1])
        if (removed, used) not in seen:
            tree(removed, used)
            seen.add((removed,used))
    return interior, period, checks-interior


if __name__ == "__main__":
    rows = []
    for d in [(2,2), (2,3), (3,3), (3,3,3), (2,3,6),
              (2,4,4), (3,4,5), (3,6,6), (4,4,4,4)]:
        rows.append(example(d))
        print(d, "feasible" if rows[-1][1] else "infeasible")
    print(sum(x for x,_,_ in rows), "trees checked for interiority")
    print(sum(t for _,t,_ in rows), "positions checked in complete joint periods")
    print(sum(y for _,_,y in rows), "schedule trees tested after removing repeats")
