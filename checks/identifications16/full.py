"""Finite checks for What all the deletions forget. Run with Python 3.10+.

These are small linear and combinatorial tests. They do not construct the
asymptotic reduction or enumerate all bases of an instance of the reduction.
"""

from itertools import combinations, product


def rank(rows, p):
    pivots = {}
    for row in rows:
        v = [a % p for a in row]
        for j, a in enumerate(v):
            if not a:
                continue
            if j not in pivots:
                pivots[j] = [(x * pow(a, -1, p)) % p for x in v]
                break
            for k, t in enumerate(pivots[j]):
                v[k] = (v[k] - a*t) % p
    return len(pivots)


def xor_rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v
                break
            v ^= pivots[j]
    return len(pivots)


def unit(i, d):
    return tuple(int(i == j) for j in range(d))


def add(u, v):
    return tuple(a+b for a, b in zip(u, v, strict=True))


def scale(a, v):
    return tuple(a*x for x in v)


def checks(signs):
    j = len(signs)
    r = 2*j-1
    cols = [unit(i, r) for i in range(r)]
    cols.extend([signs + (0,)*(j-1)]*2)
    for i in range(j-1):
        cols.extend([add(unit(i, r), scale(-1, unit(i+j, r)))]*2)
    return cols


def partitions():
    count = 0
    for p in (2, 3, 5):
        for j in range(1, 7):
            for signs in product((1,) if p == 2 else (-1, 1), repeat=j):
                cols = checks(signs)
                r = 2*j-1
                for missing in range(2*r+1):
                    first = {i+j if i == missing else i for i in range(j-1)}
                    first.update(i+(i == missing) for i in range(r, 2*r+1, 2))
                    second = set(range(2*r+1))-first-{missing}
                    for subset in (first, second):
                        assert len(subset) == rank((cols[i] for i in subset), p) == r
                    count += 1
    print("Signed check matrices, two bases after deletion over F2,F3,F5", count)


def projected():
    # H=F2^2. Each subspace is stored as (basis, bit mask of its elements).
    spaces = [((), 1), ((1,), 3), ((2,), 5), ((3,), 9), ((1, 2), 15)]
    for j in (1, 2):
        r = 2*j-1
        cols = checks((1,)*j)
        tensor = []
        for c in cols:
            tensor.append([(tuple(sum(v << (2*i) for i, b in enumerate(c) if b)
                                  for v in basis), mask) for basis, mask in spaces])
        count = full = 0
        for choice in product(*tensor):
            common, rows = 15, []
            for basis, mask in choice:
                common &= mask
                rows.extend(basis)
            price = 2*(r+1) - len(rows) + 2*xor_rank(rows)
            codim = {1: 2, 2: 1, 4: 0}[common.bit_count()]
            assert price >= 2*r + codim
            if len({mask for _, mask in choice}) == 1:
                assert price == 2*r + codim
            if price == 2*r:
                assert common == 15
                full += 1
            count += 1
        assert full == 1
        print("Product subspaces in blocks F2^2, arity", j, "candidates", count)


def plane_and_frame():
    for p in (2, 3, 5, 7):
        w, a, b, c, d = (unit(i, 5) for i in range(5))
        u, v = add(a, b), add(c, d)
        D = [add(w, scale(-1, x)) for x in (u, v)]
        for mask in range(32):
            axes = [unit(i, 5) for i in range(5) if mask & (1 << i)]
            price = 2*rank(D+axes, p)-2-len(axes)
            assert (price == 2 if not mask else price > 2)
        for bit in (0, 1):
            for z in range(p):
                test = add(scale(z, w), scale(-bit, u))
                assert (rank(D+[test], p) == 2) == (z == bit)
        # Check all slope increments and both signs by characterizing the
        # intersections by dimension and containment, including a=0.
        e, f, g = (unit(i, 3) for i in range(3))
        for t in range(p):
            x = add(e, scale(t, f))
            mid = add(x, scale(-1, g))
            q = add(e, scale(-1, g))
            assert rank([x, g, q, f], p) == 3
            assert rank([x, g, mid], p) == rank([q, f, mid], p) == 2
            for sign in (-1, 1):
                aux = add(g, scale(sign, f))
                y = add(e, scale(t+sign, f))
                assert rank([mid, aux, e, f], p) == 3
                assert rank([mid, aux, y], p) == rank([e, f, y], p) == 2
    print("Distinguished plane and projective arithmetic over F2,F3,F5,F7 passed")


def verifier():
    # One triple for each of the three NAE equations, fixed true zero wire.
    # There are 2,2,3 occurrences of the candidate input and output wires.
    for p in (2, 3, 5, 7):
        for x, y, z in product(range(p), repeat=3):
            wires = x, y, z, 0
            triples = ((1-x, 1-y, z), (1-z, x, 0), (1-z, y, 0))
            cost = sum((a+b-1) % p != 0 for tri in triples for a, b in combinations(tri, 2))
            for val, reps in zip(wires, (3, 3, 4, 3), strict=True):
                cost += reps*((val != 0)+(val != 1))
            assert cost >= 16
            assert (cost == 16) == (max(x, y, z) < 2 and z == x*y)
    print("NAE verifier including non-Boolean wire values over F2,F3,F5,F7 passed")


def trial_path(p, bit):
    """One public bit. Include both plane paths, copies and every private row."""
    members = [[] for _ in range(5)]
    W = tuple(f'w{i}' for i in range(5))
    Q = {'U': W[1:3], 'V': W[3:5]}
    private_copies = {}
    allowed = {}

    def test(member, key, xs, signs, rhs=None):
        def equation(number, terms, constant=None):
            for side in (0, 1):
                private = ('pivot', key, number, side)
                row = dict(terms)
                row[private] = 1
                if constant is not None:
                    row.update(constant)
                members[member].append(row)
        equation(0, dict(zip(xs, signs, strict=True)), rhs)
        for n, x in enumerate(xs[:-1], 1):
            dup = ('copy', key, n)
            private_copies[dup] = x
            equation(n, {x: 1, dup: -1})

    public = ['z', ('y', 'U', 1), ('y', 'V', 1)]
    signs = [1, 1, 1]
    if p != 2:
        public.append('extra')
        signs.append(1-2*bit)
    test(0, 'public', public, signs, {w: bit for w in Q['U']})
    for name, length in [('U', 3), ('V', 4)]:
        for r in range(1, 5):
            y = ('y', name, r)
            follow = ('y', name, r+1) if r < 4 else ('a', name, 0)
            allowed[y] = Q[name]
            test(r, ('first', name, r), [y, follow], [1, -1])
        for j in range(1, length+1):
            prev, terminal = ('a', name, j-1), ('t', name, j)
            allowed[prev] = allowed[terminal] = Q[name]
            test(2-j%2, ('link', name, j),
                 [prev, ('a', name, j), terminal], [1, -1, 1])
        allowed['a', name, length] = Q[name]
        test(3, ('last', name), [('a', name, length)], [1])
    for dup, x in private_copies.items():
        if x in allowed:
            allowed[dup] = allowed[x]
    return members, private_copies, allowed


def canonical(row, p, modulo_D):
    data = row.copy()
    if modulo_D:
        # w0=u and w4=u-w3 in the quotient.
        x, y = data.pop('w0', 0), data.pop('w4', 0)
        for w in ('w1', 'w2'):
            data[w] = data.get(w, 0) + x+y
        data['w3'] = data.get('w3', 0) - y
    return frozenset((k, a % p) for k, a in data.items() if a % p)


def transform(row, moves):
    out = {}
    for x, a in row.items():
        for y, b in moves.get(x, {x: 1}).items():
            out[y] = out.get(y, 0) + a*b
    return out


def path():
    count = 0
    for p, bit in product((2, 3, 5, 7), (0, 1)):
        source, copies, allowed = trial_path(p, bit)
        target, _, _ = trial_path(p, 1-bit)

        def verify(moves, omit=-1):
            for r, old in enumerate(source):
                if r == omit:
                    continue
                # Every row has a different pivot, up to swapping a pair.
                image = {canonical(transform(row, moves), p, r == 0) for row in old}
                goal = {canonical(row, p, r == 0) for row in target[r]}
                assert len(goal) == len(old) and image == goal

        c, d = [('pivot', 'public', 0, a) for a in (0, 1)]
        u, v = ('w1', 'w2'), ('w3', 'w4')
        if p == 2:
            perm = {c: {d: 1, 'w1': 1, 'w2': 1}, d: {c: 1, 'w1': 1, 'w2': 1}}
            pair = [{c: 1}, {d: 1, 'w1': 1, 'w2': 1}]
        else:
            perm = {'extra': {'extra': -1, 'w1': 1, 'w2': 1}}
            pair = [{c: 1, 'extra': sign, **{w: -sign*pow(2, -1, p) for w in u}}
                    for sign in (1, -1)]
        for j in range(2):
            assert canonical(transform(pair[j], perm), p, False) == canonical(pair[1-j], p, False)
        verify(perm)
        verify({}, 0)
        count += 1
        for kind, length, plane in [('right', 4, u), ('U', 3, u), ('V', 4, v)]:
            for j in range(1, length+1):
                sign = 1-2*bit
                name = 'U' if kind == 'right' else kind
                changes = {('y', name, i): sign
                           for i in range(1, (j if kind == 'right' else 4)+1)}
                if kind != 'right':
                    changes.update({('a', name, i): sign for i in range(j)})
                    changes['t', name, j] = -sign
                changes.update({dup: changes[x] for dup, x in copies.items() if x in changes})
                for x in changes:
                    assert plane == allowed[x]
                    if x[0] == 't':
                        assert (x[1], x[2]) == (kind, j)
                moves = {x: {x: 1, **{w: a for w in plane}} for x, a in changes.items()}
                if p != 2:
                    moves['extra'] = {'extra': -1}
                verify(moves, j if kind == 'right' else -1)
                count += 1
    print("Two-plane path, public-bit toggles under each deletion over F2,F3,F5,F7", count)


def independent(xs, mask=-1):
    out = []
    for x in xs:
        if xor_rank([y & mask for y in out] + [x & mask]) > len(out):
            out.append(x)
    return out


def alignment():
    # Greedy selection of occurrences followed by completion of the new basis.
    count, repeated, positive = 0, 0, 0
    for d in (3, 4):
        for B in combinations(range(1, 1 << d), d):
            if xor_rank(B) < d:
                continue
            options = [X for k in range(d+1) for X in combinations(B, k)]

            def nearest(mask):
                def score(X):
                    plus = xor_rank(x & ~mask for x in X)
                    minus = mask.bit_count()+plus-len(X)
                    return plus+minus, minus, plus, X
                return min(score(X) for X in options)

            approx = [nearest(mask) for mask in range(1 << d)]
            for w in (1, 2):
                W = (1 << w)-1
                masks = [[1 << k for k in range(w, d)]]
                if d-w > 1:
                    masks.append([1 << w, ((1 << d)-1) ^ W ^ (1 << w)])
                for blocks in masks:
                    for shifts in product(range(1 << w), repeat=len(blocks)):
                        losses = [approx[E | S] for E, S in zip(blocks, shifts, strict=True)]
                        axes = [1 << k for k in range(w)]
                        D = sum(approx[a][0] for a in axes) + sum(l[0] for l in losses)
                        plus = sum(l[2] for l in losses)
                        occurrences = []
                        for E, S, (_, _, _, X) in zip(blocks, shifts, losses, strict=True):
                            for x in independent(X, E):
                                occurrences.append((x, x & (E | S)))
                        orig = [x for x, _ in occurrences]
                        repeated += len(orig) != len(set(orig))
                        selected = independent(orig, ~W)
                        assert len(orig)-len(selected) <= plus
                        replacement = {}
                        for x, y in occurrences:
                            if x in selected:
                                replacement.setdefault(x, y)
                        assert xor_rank(k ^ v for k, v in replacement.items()) <= plus
                        replacement.update({a: a for a in axes if a in B})
                        slots = [x for x in B if x not in replacement]
                        assert len(slots) <= D
                        for i in range(d):
                            y = 1 << i
                            if xor_rank([*replacement.values(), y]) > len(replacement):
                                replacement[slots.pop()] = y
                        assert not slots and xor_rank(replacement.values()) == d
                        assert xor_rank(k ^ v for k, v in replacement.items()) <= D+plus
                        count += 1
                        positive += D > 0 and 2*D < d
    print("Alignment over F2, dimension 3 or 4, unordered bases and prescribed sets", count)
    print("Cases with repeated occurrences", repeated)
    print("Cases where 0 < 2D < ambient dimension", positive)


def batching():
    # Verify the compressed list of block names used by each right member.
    count = 0
    for R, odd in product(range(4, 15), (False, True)):
        def appendix(label, arity):
            return [(label, j) for j in range(3*arity-1)]
        public = ['wires', ('y', 'U', 1), ('y', 'V', 1)]
        if odd:
            public.append('extra')
        public.extend(appendix('public', len(public)))
        assert len(set(public)) == len(public)
        for r in range(1, R+1):
            roles = []
            for plane in ('U', 'V'):
                roles.append(('y', plane, r % 2))
                roles.append(('y', plane, (r+1) % 2) if r < R else ('a', plane, 0))
                roles.extend(appendix(('first', plane), 2))
                if r in (1, 2):
                    roles.extend([('a', plane, 0), ('a', plane, 1), ('t', plane)])
                    roles.extend(appendix(('links', plane, r), 3))
                elif r == 3:
                    roles.append(('a', plane, 1))
                    roles.extend(appendix(('last', plane), 1))
            colors = ['wires', 'red', 'blue', 'green']
            for i, j in combinations(colors, 2):
                for test in ([i], [i, j, 'copy'], [i, 'copy', 'copy2']):
                    member = roles + test + [('scalar', k) for k in range(2 if len(test) == 1 else 4)]
                    assert len(member) == len(set(member))
                    count += 1
    print("Compressed block allocations in positive members", count)


def padded_anchors():
    # Coordinate masks for the left-label construction. The small value N=16
    # is used only to check the set identities, not the quantitative estimate.
    cases = 0
    for m, R, regime in product((1, 2, 3), (4, 5), ('small', 'balanced', 'extreme')):
        N = 16
        plane = {1: 6, 2: 24}
        index = 5

        def allocate(size):
            nonlocal index
            first = index
            index += size
            return ((1 << size)-1) << first

        blocks = [('bit', 1, 1), ('fixed', 0, 1), ('T1', 6, 2), ('T2', 24, 1)]
        blocks += [('P'+str(j), 0, 1) for j in range(R+1)]
        directs = [(f'w{j}', 1 << j, 2 if j in (1, 2) else 1) for j in range(5)]
        length = {q: 3*N*sum(owner == q for _, _, owner in blocks + directs) for q in plane}
        raw = {'bit': allocate(4), 'fixed': allocate(3)}
        terminals = {q: [allocate(m) for _ in range(length[q])] for q in plane}
        for q in plane:
            raw[f'T{q}'] = sum(terminals[q])
        D = index
        assert D < (1 << N)
        right = ([m]*(R+1) if regime == 'small' else
                 [D//(R+1)]*(R+1) if regime == 'balanced' else [D-R*m]+[m]*R)
        assert min(right) >= m and sum(right) <= D
        for j in range(R+1):
            raw[f'P{j}'] = allocate(D-right[j])
        tags = {}
        for name, axes, q in blocks:
            width = raw[name].bit_count()
            offset = (raw[name] & -raw[name]).bit_length()-1
            for bit in range(N):
                right = sum(1 << (i+offset) for i in range(width) if (i >> bit) & 1)
                tags[name, bit] = (right ^ raw[name], right)
        family = set()
        for name, axes, q in directs + blocks:
            target = axes | raw.get(name, 0)
            actual = []
            for j in range(3*N):
                S = target
                if j >= N and name in raw:
                    bit, digit = divmod(j-N, 2)
                    S = axes | tags[name, bit][digit]
                available = [raw[f'P{r}'] for r in range(R+1) if f'P{r}' != name]
                pair = available[:2] if j % 2 else available[2:4]
                assert len(pair) == 2 and sum(t.bit_count() for t in pair) >= D
                n = D - m - S.bit_count()
                assert 0 <= n <= D-m
                extra = 0
                for fill in pair:
                    k = min(n, fill.bit_count())
                    extra |= (fill & -fill) * ((1 << k)-1)
                    n -= k
                assert not n
                t = terminals[q].pop()
                X = extra | S | t
                assert X.bit_count() == D and X not in family
                assert (X & target) == S
                assert (X & (raw[f'T{q}'] | plane[q])) == t
                family.add(X)
                actual.append(X)
                cases += 1
            for j in range(0, N, 2):
                assert (actual[j] & actual[j+1]) == target
            if name in raw:
                # Every position has a unique address. Test the first,
                # middle and final position by taking the actual intersections.
                first = raw[name] & -raw[name]
                width = raw[name].bit_count()
                for i in {0, width//2, width-1}:
                    found = target
                    for bit in range(N):
                        found &= actual[N + 2*bit + ((i >> bit) & 1)]
                    assert found == axes | (first << i)
        assert not any(terminals.values())
    print("Equal-rank left members, paired intersections and terminal recovery", cases)


def graph_price():
    count = 0
    # K is a row pair with one private position c in the first coordinate.
    # Two new positions are attached to c by pair lines.
    for p in (2, 3, 5, 7):
        axes = [unit(i, 6) for i in range(6)]
        c, c2, e, w, u, v = axes
        for sign in (1, -1):
            K = [add(add(z, e), scale(sign, w)) for z in (c, c2)]
            new = K+[add(c, u), add(c, v)]
            assert rank(K+[c], p) == 3
            for z in (u, v):
                assert rank(new+[c, z], p) == 5
            for mask in range(64):
                J = [a for i, a in enumerate(axes) if (mask >> i) & 1]
                J0 = [a for a in J if a not in (u, v)]
                gap = ((2*rank(new+J, p)-len(new)-len(J))
                       - (2*rank(K+J0, p)-len(K)-len(J0)))
                assert gap >= 0
                if c in J and u in J and v in J:
                    assert gap == 0
                count += 1
    print("Equal-rank right extensions, prices and pair lines over F2,F3,F5,F7", count)


if __name__ == "__main__":
    partitions()
    projected()
    plane_and_frame()
    verifier()
    path()
    alignment()
    batching()
    padded_anchors()
    graph_price()
