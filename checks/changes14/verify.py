"""Checks for Reconstructing a finite ring from triples. Python 3.10+, no packages."""
from itertools import permutations, product
from math import gcd, lcm, prod


def ring(name):
    """Examples encoded with 0 and 1 as additive and multiplicative identities."""
    if name in ('Z4', 'F2', 'F3', 'Z6', 'Z8', 'Z9'):
        n = int(name[-1])
        return n, lambda a, b: (a + b) % n, lambda a, b: (a * b) % n
    if name == 'equal_diagonal':
        # Upper triangular binary 3 by 3 matrices a I + b E12 + c E23 + d E13.
        def mul(x, y):
            return ((x if y & 1 else 0) ^ (y & 14 if x & 1 else 0)
                    ^ (8 if x & 2 and y & 4 else 0))
        return 16, int.__xor__, mul
    if name == 'UT2':
        # Upper triangular binary matrices, coded as a I + b E11 + c E12.
        def mul(x, y):
            a, b, c = x & 1, x >> 1 & 1, x >> 2
            d, e, f = y & 1, y >> 1 & 1, y >> 2
            return a*d + 2*(a*e ^ b*d ^ b*e) + 4*(a*f ^ b*f ^ c*d)
        return 8, int.__xor__, mul
    if name == 'F2[t]/t^3':
        def mul(x, y):
            return ((x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
                    ^ (x << 2 if y & 4 else 0)) & 7
        return 8, int.__xor__, mul
    # F2[t]/(t^2 - c), coded as a+bt. c=2 is F2 x F2 and c=3 gives F4.
    c = {'dual': 0, 'split': 2, 'F4': 3}[name]
    def mul(x, y):
        return ((x if y & 1 else 0) ^ (2 if x & 1 and y & 2 else 0)
                ^ (c if x & y & 2 else 0))
    return 4, int.__xor__, mul


def changes(name, rank):
    n, add, mul = ring(name)
    rows = list(product(range(n), repeat=rank))
    index = {v: j for j, v in enumerate(rows)}
    units = [a for a in range(n) if any(mul(a, b) == 1 for b in range(n))]
    generators = []
    for i, j in product(range(rank), repeat=2):
        for a in units if i == j else range(1, n):
            def act(x):
                y = list(x)
                y[j] = mul(x[i], a) if i == j else add(x[j], mul(x[i], a))
                return index[tuple(y)]
            perm = tuple(map(act, rows))
            assert len(set(perm)) == len(rows)
            generators.append(perm)
    return rows, generators


def partitions(gens, k):
    """Return unlabelled orbits on k-tuples by orbit traversal."""
    N = len(gens[0])
    seen = set()
    out = []
    for t in product(range(N), repeat=k):
        if t in seen:
            continue
        seen.add(t)
        orb = [t]
        for u in orb:
            for g in gens:
                v = tuple(g[j] for j in u)
                if v not in seen:
                    seen.add(v)
                    orb.append(v)
        out.append(orb)
    return out


def check_relabelling():
    # Under the common coding the coordinate map is 0,1,t,1+t -> 0,1,2,3.
    for n in (2, 3):
        rows, ga = changes('dual', n)
        _, gb = changes('Z4', n)
        pa = {frozenset(o) for o in partitions(ga, 2)}
        pb = {frozenset(o) for o in partitions(gb, 2)}
        assert pa == pb
        print('rank', n, 'identical pair partitions,', len(pa), 'orbits')
        if n == 2:
            # The coordinate correction is an involution swapping entries
            # a -> a+2, b -> b+2 when a and b are both odd.
            h = [rows.index((a ^ 2, b ^ 2) if a & b & 1 else (a, b)) for a, b in rows]
            def closure(gs):
                seen = {tuple(range(len(h)))}
                todo = list(seen)
                for f in todo:
                    for g in gs:
                        fg = tuple(f[g[i]] for i in range(len(h)))
                        if fg not in seen:
                            seen.add(fg)
                            todo.append(fg)
                return seen
            ha = {tuple(h[g[h[i]]] for i in range(len(h))) for g in closure(ga)}
            hb = closure(gb)
            assert ha == hb and len(hb) == 96
            print('rank 2 full groups conjugate, order', len(hb))


def diagonal(N, P, equations):
    """Quotient of (Z/N)^P by the relations for a prime power N."""
    # At each pivot eliminate one variable and track original labels.
    pos = {x: i for i, x in enumerate(P)}
    rows = []
    for x, y, z in equations:
        a = [0] * len(P)
        for v, c in ((x, 1), (y, 1), (z, -1)):
            a[pos[v]] = (a[pos[v]]+c) % N
        rows.append(a)
    lab = [[int(x == y) for y in P] for x in P]
    mod = []
    digits = []
    for t in range(len(P)):
        piv = N
        for i, row in enumerate(rows):
            for j, r in enumerate(row):
                if r and gcd(r, N) < piv:
                    piv, ki, kj = gcd(r, N), i, j
                    if piv == 1:
                        break
            if piv == 1:
                break
        if piv == N:
            kj = 0
            extra = []
        else:
            a = rows.pop(ki)
            scale = pow(a[kj] // piv, -1, N)
            a = [scale * r % N for r in a]
            assert a[kj] == piv
            extra = [(j, r // piv) for j, r in enumerate(a) if j != kj and r]
        if piv > 1:
            digits.append([r[kj] % piv for r in lab])
            mod.append(piv)
            if prod(mod) > len(P)**2:
                return None
        keep = []
        for group in (rows, lab):
            for r in group:
                pivot = r[kj]
                if pivot:
                    for j, a in extra:
                        r[j] = (r[j] - pivot*a) % N
                r.pop(kj)
                if group is rows and any(r):
                    keep.append(r)
        rows = keep
    points = {x: tuple(col[i] for col in digits) for i, x in enumerate(P)}
    return tuple(mod), points


def prime_powers(m):
    p = 2
    while m > 1:
        q = 1
        while m % p == 0:
            q *= p
            m //= p
        if q > 1:
            yield q
        p += 1


def sizes(t):
    # |P| < |V| <= |P|^2, and |V| is a perfect power of exponent at least two.
    guesses = set()
    for r in range(2, t+1):
        m = r*r
        while m <= t*t:
            if m > t:
                guesses.add(m)
            m *= r
    return sorted(guesses)


def presentation(P, equations, guesses):
    for m in guesses:
        mod, labels = (), {x: () for x in P}
        for q in prime_powers(m):
            comp = diagonal(q, P, equations)
            if comp is None:
                break
            factors, coords = comp
            mod += factors
            labels = {x: labels[x]+coords[x] for x in P}
        else:
            if prod(mod) <= len(P)**2 and len(set(labels.values())) == len(P):
                return mod, labels
    return None


def reconstruct(triples):
    """Compute the rank and ring tables from full or primitive triple orbits."""
    P = max(([x for x, y, z in o if x == y == z] for o in triples), key=len)
    E = max(([(x, y) for x, y, z in o if y == z] for o in triples), key=len)
    pset, eset = set(P), set(E)
    assert all(x in pset and y in pset for x, y in E)
    parts = [o for o in triples if all(x in pset for x in o[0])]
    number = {t: i for i, o in enumerate(parts) for t in o}
    p = P[0]
    found = []
    guesses = sizes(len(P))
    for o in parts:
        if (o[0][0], o[0][1]) not in eset or len(o) != len(E):
            continue
        assert set((x, y) for x, y, z in o) == eset
        # Cheap consequences of an injective abelian presentation.
        if len({(x, z) for x, y, z in o}) != len(E):
            continue
        if set(o) != {(y, x, z) for x, y, z in o}:
            continue
        # Test associativity only where both bracketings exist.
        op = {(x, y): z for x, y, z in o}
        if any(op[u, z] != op[x, v]
               for x, y, u in o for z in P
               if (v := op.get((y, z))) is not None and (u, z) in op and (x, v) in op):
            continue
        diag = presentation(P, o, guesses)
        if diag is None:
            continue
        mod, labels = diag
        N = prod(mod)
        guesses = [N]
        def combine(a, b, sign=1):
            return tuple((u+sign*v) % m for u, v, m in zip(a, b, mod))
        def relations(table):
            return all(combine(table[x], table[y]) == table[z] for x, y, z in o)
        assert relations(labels)
        diff = {(x, y): combine(labels[x], labels[y], -1) for x, y in product(P, repeat=2)}
        reps = {v: pair for pair, v in diff.items()}
        assert len(reps) == prod(mod) == N
        endos = {}
        for h, (y, z) in reps.items():
            image = {}
            for a, b, c in parts[number[p, y, z]]:
                if image.setdefault(a, diff[b, c]) != diff[b, c]:
                    break
            else:
                assert len(image) == len(P)
                if relations(image):
                    endos[h] = image
        assert endos[labels[p]] == labels
        # Number zero and the identity first. Composition acts on the left.
        zero, one = combine(labels[p], labels[p], -1), labels[p]
        keys = [zero, one] + sorted(set(endos) - {zero, one})
        number_of = {v: i for i, v in enumerate(keys)}
        table = {}
        for i, h in enumerate(keys):
            for j, k in enumerate(keys):
                a, b = reps[k]
                table[i, j] = (number_of[combine(h, k)],
                               number_of[combine(endos[h][a], endos[h][b], -1)])
        found.append((len(endos), lcm(*mod), table))
    order = max(r for r, _, _ in found)
    rank = 2
    while order**rank < N:
        rank += 1
    assert order**rank == N
    return rank, found


def matches(table, size, add, mul):
    # A separate exhaustive isomorphism test for these small examples only.
    for perm in permutations(range(2, size)):
        f = (0, 1) + perm
        if all((f[a], f[b]) == (add(f[x], f[y]), mul(f[x], f[y]))
               for (x, y), (a, b) in table.items()):
            return True
    return False


def check_tables(name, n, found):
    r, add, mul = ring(name)
    assert max(m for m, _, _ in found) == r
    largest = [table for m, _, table in found if m == r]
    units = [x for x in range(r) if any(mul(x, y) == 1 for y in range(r))]
    for u in range(r if n == 2 else 1):
        if mul(u, u) or any(mul(u, x) != mul(x, u) for x in range(r)):
            continue
        if any(mul(u, v) != u for v in units):
            continue
        def plus(x, y):
            return add(add(x, y), mul(u, mul(x, y)))
        witness = next(i for i, table in enumerate(largest) if matches(table, r, plus, mul))
        largest.pop(witness)
    assert not largest


def anchored_relabellings(triples, first, second, primitive=True):
    """Exhaust all relabellings fixing an ordered basis in rank two.

    The search permits permutation of the parts. Partial maps are discarded
    only on a conflict between orbit labels or unequal orbit sizes.
    """
    P = max(([a for a, b, c in o if a == b == c] for o in triples), key=len)
    P = set(P)
    points = P if primitive else {a for o in triples for a, b, c in o if a == b == c}
    orbs = {t: i for i, o in enumerate(triples) for t in o}
    order = [first, second] + sorted(points - {first, second})
    sizes = [len(o) for o in triples]
    # Group the triples by the last argument to acquire an image.
    levels = {x: [] for x in order}
    position = {x: i for i, x in enumerate(order)}
    for t in product(order, repeat=3):
        levels[max(t, key=position.get)].append((t, orbs[t]))
    f, taken = {}, set()
    def extend(i, forward, back):
        if i == len(order):
            return (1, int(all(x == y for x, y in forward.items())))
        x = order[i]
        all_maps = fixed = 0
        for y in ([x] if i < 2 else order):
            if y in taken or (x in P) != (y in P):
                continue
            f[x] = y
            a, b = forward.copy(), back.copy()
            for (u, v, w), j in levels[x]:
                k = orbs[f[u], f[v], f[w]]
                if sizes[j] != sizes[k] or a.setdefault(j, k) != k or b.setdefault(k, j) != j:
                    break
            else:
                taken.add(y)
                count, exact = extend(i+1, a, b)
                taken.remove(y)
                all_maps += count
                fixed += exact
        return all_maps, fixed
    return extend(0, {}, {})


def chain_data(primitive):
    """Read the filtration from the pair partition on primitive rows alone."""
    pairs = [[(x, y) for x, y, z in o] for o in primitive if o[0][1] == o[0][2]]
    largest = max(pairs, key=len)
    points = {x for x, y in largest}
    units = [dict(o) for o in pairs if len(o) == len(points)]
    assert all(set(g) == points and set(g.values()) == points for g in units)
    stabilizers = set()
    for o in pairs:
        if o is largest:
            continue
        x, y = o[0]
        relation = set(o)
        stabilizers.add(frozenset(j for j, g in enumerate(units) if (g[x], y) in relation))
    steps = sorted(stabilizers, key=len)
    assert all(a < b for a, b in zip(steps, steps[1:]))
    d = len(steps)
    q = next(i for i in range(2, len(units)+2) if (i-1)*i**(d-1) == len(units))
    assert list(map(len, steps)) == [q**i for i in range(d)]
    n = next(i for i in range(2, len(points)+1) if (q**i-1)*q**(i*(d-1)) == len(points))
    return q, d, n


def check_recovery():
    # (order of commutant, exponent of the additive group)
    expected = {
        ('F2', 2): [(2, 2)], ('F4', 2): [(4, 2)], ('split', 2): [(4, 2)],
        ('dual', 2): [(4, 2), (4, 4)], ('Z4', 2): [(4, 2), (4, 4)],
        ('Z8', 2): [(8, 8), (8, 8)], ('F2[t]/t^3', 2): [(8, 2), (8, 4)],
        ('UT2', 2): [(4, 4), (8, 2)], ('F3', 2): [(3, 3)],
        ('Z6', 2): [(6, 6)], ('Z9', 2): [(9, 9)],
        ('dual', 3): [(4, 2)], ('Z4', 3): [(4, 4)],
    }
    # With two basis rows fixed, count relabellings on primitive and full sets.
    anchored = {'F2': (1, 1), 'F3': (1, 1), 'F4': (2, 2), 'split': (2, 2),
                'dual': (1, 1), 'Z4': (1, 1), 'Z6': (1, 2), 'Z8': (2, 4),
                'F2[t]/t^3': (2, 4), 'UT2': (2, 72)}
    chains = {'F2': (2, 1), 'F3': (3, 1), 'F4': (4, 1), 'dual': (2, 2),
              'Z4': (2, 2), 'Z8': (2, 3), 'F2[t]/t^3': (2, 3), 'Z9': (3, 2)}
    for (name, n), ans in expected.items():
        rows, generators = changes(name, n)
        triples = partitions(generators, 3)
        # Repeat from primitive points alone, with new labels and no size hint.
        P = max(([a for a, b, c in o if a == b == c] for o in triples), key=len)
        index = {x: len(P)-1-i for i, x in enumerate(P)}
        restricted = [[(index[x], index[y], index[z]) for x, y, z in o]
                      for o in reversed(triples) if all(x in index for x in o[0])]
        if name in chains:
            assert chain_data(restricted) == (*chains[name], n)
        for given in (triples, restricted):
            rank, found = reconstruct(given)
            got = sorted((m, exponent) for m, exponent, _ in found)
            assert rank == n and got == ans
            check_tables(name, n, found)
        print(name, n, 'full and primitive', len(rows), len(P),
              'recovered (commutant order, exponent)', got)
        if n == 2 and name in anchored:
            e = rows.index((1, 0)), rows.index((0, 1))
            counts = tuple(anchored_relabellings(triples, *e, primitive=mode)
                           for mode in (True, False))
            assert counts == tuple((v, 1) for v in anchored[name])
            print('  fixing a basis, (all, each orbit separately)', *counts)


    print('primitive pair filtrations and ranks', sum(name in chains for name, n in expected))


def check_section():
    identity = (1,0,0,0,1,0,0,0,1)
    generators = [(0,1,0,0,0,1,1,0,0), (1,1,0,0,3,0,0,2,3)]
    def mul(a, b):
        return tuple(sum(a[3*i+k]*b[3*k+j] for k in range(3)) % 4
                     for i in range(3) for j in range(3))
    todo = [identity]
    seen = set(todo)
    for a in todo:
        for b in generators:
            v = mul(a, b)
            if v not in seen:
                todo.append(v)
                seen.add(v)
    red = {tuple(t % 2 for t in a) for a in seen}
    assert len(seen) == len(red) == 7*6*4
    print('rank 3 split subgroup %d, reductions %d' % (len(seen), len(red)))


def check_shift_graphs():
    # Matrix factor Mat_2(F_2) in rank two. A primitive reduced row has two
    # distinct nonzero rows of four bits. Test every permitted shifted graph.
    rows = {x: {x[0], x[1], x[0] ^ x[1]} for x in product(range(1, 16), repeat=2)
            if x[0] != x[1]}
    assert len(rows) == 210
    adjacent = {x: {y for y in rows if rows[x].isdisjoint(rows[y])} for x in rows}
    assert all(len(others) == 16*6 for others in adjacent.values())
    graphs = 0
    for a, b in product(range(16), repeat=2):
        if a and b:
            continue
        shifted = {x: (x[0] ^ a, x[1] ^ b) for x in rows
                   if (x[0] ^ a, x[1] ^ b) in rows}
        todo = [next(iter(shifted))]
        seen = set(todo)
        for x in todo:
            for y in adjacent[x]:
                if y in shifted and y not in seen and shifted[y] in adjacent[shifted[x]]:
                    todo.append(y)
                    seen.add(y)
        assert seen == shifted.keys()
        graphs += 1
    print('Mat_2(F_2) primitive rows', len(rows), 'connected translated graphs', graphs)


def check_discrepancy():
    # The three bits are coefficients of 1,s,t, with radical square zero.
    def mul(x, y):
        return (x if y & 1 else 0) ^ (y & 6 if x & 1 else 0)
    def old_sum(x, y):
        return x ^ y ^ ((mul(x, y) << 1) & 7)
    def twist(x, y):
        return x ^ y ^ mul(2, mul(x, y))
    def f(x):
        return old_sum(1, x ^ 1) if x & 1 else x
    assert len(set(map(f, range(8)))) == 8
    for x, y in product(range(8), repeat=2):
        assert f(mul(x, y)) == mul(f(x), f(y))
        assert f(twist(x, y)) == old_sum(f(x), f(y))
    print('square-zero radical example, ring isomorphism on all 64 input pairs')


def check_noncommutative():
    """One indecomposable ring with both central and noncentral corrections."""
    r, add, mul = ring('equal_diagonal')
    rows, generators = changes('equal_diagonal', 2)
    assert all(mul(mul(x, y), z) == mul(x, mul(y, z))
               for x, y, z in product(range(r), repeat=3))
    assert mul(2, 4) == 8 and mul(4, 2) == 0
    T = [u for u in range(0, r, 2) if all(mul(u, v) == u for v in range(1, r, 2))]
    assert T == [0, 4, 8, 12]
    points = range(len(rows))
    def scale(a, x):
        return 16*mul(a, rows[x][0]) + mul(a, rows[x][1])
    def correction(x, y):
        v, w = x & 17, y & 17
        if not v or not w:
            return 0
        return u * (v if v == w else v ^ w)
    sizes = []
    for u in T:
        op = [bytes(x ^ y ^ correction(x, y) for y in points) for x in points]
        def additive(g):
            return all(g[op[x][y]] == op[g[x]][g[y]] for x in points for y in points)
        assert all(additive(g) for g in generators)
        commutes = [a for a in range(r) if additive(tuple(scale(a, x) for x in points))]
        assert commutes == [a for a in range(r) if mul(u, a) == mul(a, u)]
        sizes.append(len(commutes))
    assert sizes == [16, 8, 16, 8]
    # For u = E13, conjugate each generator and check the actual matrix action
    # for the twisted scalars in both coordinates.
    u = 8
    h = [x ^ (17*u if x & 17 == 17 else 0) for x in points]
    for g in generators:
        f = [h[g[h[x]]] for x in points]
        for x, (a, b) in enumerate(rows):
            v, w = scale(a, f[16]), scale(b, f[1])
            assert f[x] == v ^ w ^ (u * (v & w & 17))
    print('equal diagonal upper triangular 3 by 3, generators', len(generators),
          'commuting scalars', sizes)


def check_lengths():
    # Compare distributions of unit orders over the binary residue field.
    agreeing = []
    for d in range(2, 11):
        def order(x, square):
            o = 1
            while x != 1:
                x = square(x) % (1 << d)
                o *= 2
                assert o <= 1 << d
            return o
        def poly_square(x):
            return sum(((x >> i) & 1) << (2*i) for i in range(d))
        units = range(1, 1 << d, 2)
        if sorted(order(x, poly_square) for x in units) == sorted(order(x, lambda y: y*y) for x in units):
            agreeing.append(d)
    assert agreeing == [2, 4, 5]
    print('binary unit order distributions agree at lengths', agreeing, 'among 2 through 10')
    # Characteristic two, length three. Compare idempotents and square-zero maps.
    for name, n, expected in [('F2', 2, (8, 4)), ('F2', 3, (58, 22)), ('F4', 2, (22, 16))]:
        q, add, mul = ring(name)
        idem = nil = 0
        for A in product(range(q), repeat=n*n):
            squared = []
            for i, j in product(range(n), repeat=2):
                s = 0
                for k in range(n):
                    s = add(s, mul(A[i*n+k], A[k*n+j]))
                squared.append(s)
            idem += tuple(squared) == A
            nil += not any(squared)
        assert (idem, nil) == expected
        print('length 3 residue', name, 'rank', n, 'idempotent and square-zero counts', idem, nil)


if __name__ == '__main__':
    check_relabelling()
    check_recovery()
    check_section()
    check_shift_graphs()
    check_discrepancy()
    check_lengths()
    check_noncommutative()
