"""Compute equations over Z, then enumerate projective points over small prime fields.
The two slots z and z-bar are independent polynomial variables after polarization.
No numerical differentiation or floating point arithmetic is used.
"""
from itertools import product, permutations, combinations
from collections import defaultdict


def orbitals(group):
    n = len(group[0])
    pairs = {(i, j) for i in range(n) for j in range(n) if i != j}
    result = []
    while pairs:
        i, j = min(pairs)
        orbit = {(g[i], g[j]) for g in group}
        result.append(orbit)
        pairs -= orbit
    return result


def equations(group):
    # Output component i has z_i^2 w_i, z_i z_j w_j, z_j^2 w_i.
    n = len(group[0])
    parts = orbitals(group)
    terms = [(i, i, i, i, 0) for i in range(n)]
    for r, orbit in enumerate(parts):
        for i, j in sorted(orbit):
            terms.extend([(i, i, j, j, 1 + 2*r), (i, j, j, i, 2 + 2*r)])
    # Matrices of the coefficients of z_k w_l in the complex Jacobian.
    matrices = defaultdict(list)
    for i, a, b, l, variable in terms:
        matrices[b,l].append((i, a, variable))
        matrices[a,l].append((i, b, variable))
    eq = set()
    for A, B in combinations(matrices.values(), 2):
        entries = defaultdict(lambda: defaultdict(int))
        for u, v, sign in [(A, B, 1), (B, A, -1)]:
            for i, j, a in u:
                for k, l, b in v:
                    if j == k:
                        entries[i,l][min(a,b),max(a,b)] += sign
        for entry in entries.values():
            row = tuple(sorted((i, j, x) for (i,j),x in entry.items() if x))
            if row:
                eq.add(row if row[0][2] > 0 else tuple((i,j,-x) for i,j,x in row))
    return parts, sorted(eq, key=lambda e: (len(e),e))


def expected(group, parts, p):
    n = len(group[0])
    identity = tuple(range(n))
    points = {(1,) + (0,)*(2*len(parts))}
    for t in permutations(range(n)):
        if t == identity or any(t[t[i]] != i for i in identity):
            continue
        if not all(t[g[i]] == g[t[i]] for g in group for i in identity):
            continue
        matching = {(i,t[i]) for i in identity}
        j = 1 + 2*parts.index(matching)
        for sign in [1, -1]:
            v = [1] + [0]*(2*len(parts))
            v[j:j+2] = [2,sign % p]
            points.add(tuple(v))
    return points


def tangent_rank(v, rows, p):
    basis = {}
    for row in rows:
        der = [0]*len(v)
        for i,j,c in row:
            der[i] += c*v[j]
            der[j] += c*v[i]
        for i in range(len(v)):
            a = der[i] % p
            if not a:
                continue
            if i in basis:
                der = [(u - a*w) % p for u,w in zip(der,basis[i])]
            else:
                basis[i] = [(u*pow(a,-1,p)) % p for u in der]
                break
    return len(basis)


def points(dim,p):
    for j in range(dim):
        for rest in product(range(p),repeat=dim-j-1):
            yield (0,)*j + (1,) + rest


def cyclic(n):
    return [tuple((a+b) % n for b in range(n)) for a in range(n)]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    groups = {'C2':cyclic(2), 'C3':cyclic(3), 'S3':list(permutations(range(3))),
              'C4':cyclic(4), 'V4':[tuple(a^b for b in range(4)) for a in range(4)],
              'S4':list(permutations(range(4)))}
    checked = 0
    print('G  prime  variables  tested  solutions  projective-tangent-dimension')
    for name, group in groups.items():
        parts, rows = equations(group)
        dim = 1 + 2*len(parts)
        for p in (3,5,7):
            answers = set()
            count = 0
            for v in points(dim,p):
                count += 1
                if all(sum(a*v[i]*v[j] for i,j,a in row) % p == 0 for row in rows):
                    answers.add(v)
                    assert tangent_rank(v,rows,p) == dim-1
            assert count == (p**dim-1)//(p-1)
            assert answers == expected(group,parts,p)
            checked += count
            print(name,p,dim,count,len(answers),0)
    print('total',checked)
