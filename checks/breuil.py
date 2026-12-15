"""Test interpolation inside (Z/p^r)[[u]] by two independent length calculations."""


def span(gens, n, modulus):
    zero = (0,) * n
    out = {zero}
    for x in gens:
        if x not in out:
            out = {tuple((b + a * c) % modulus for b, c in zip(y, x))
                   for y in out for a in range(modulus)}
    return out


def generators(elements, n, modulus):
    # Greedily generate each intersection as an additive group.
    chosen = []
    covered = {(0,) * n}
    for x in sorted(elements):
        if x not in covered:
            chosen.append(x)
            covered = span(chosen, n, modulus)
    assert covered == elements
    return chosen


def shifts(polys, n):
    return [((0,) * i + x + (0,) * n)[:n] for x in polys for i in range(n)]


def logp(value, p):
    exponent = 0
    while value > 1:
        value, rem = divmod(value, p)
        assert rem == 0
        exponent += 1
    return exponent


def layers(polys, n, p, r):
    """Dimensions of p^i Q / p^(i+1) Q for Q truncated at v^n, by Smith pivots."""
    rows = [x for x in shifts(polys, n) if any(x)]
    modulus = p ** r
    cols = n
    result = []
    for i in range(r):
        unit = p ** i
        for j in range(n):
            pivot = next((x for x in rows if x[j] % (unit * p)), None)
            if pivot is None:
                continue
            rows.remove(pivot)
            inv = pow(pivot[j] // unit, -1, modulus)
            pivot = tuple(t * inv % modulus for t in pivot)
            assert pivot[j] == unit
            for k, x in enumerate(rows):
                if x[j]:
                    factor, rem = divmod(x[j], unit)
                    assert rem == 0
                    rows[k] = tuple((a - factor * b) % modulus for a, b in zip(x, pivot))
            cols -= 1
        result.append(cols)
    return result


def check(p, r, n, polys, d):
    # The ideal includes u^n, so residues to depth n determine all J_i.
    modulus = p ** r
    ideal = span(shifts(polys, n), n, modulus)
    columns = []
    intersections = []
    previous = 0
    for h in range(n + 1):
        # Exhaustively count the original quotients modulo (p^i, u^h).
        sizes = [i * h - logp(len({tuple(c % (p ** i) for c in x[:h])
                                   for x in ideal}), p) for i in range(r + 1)]
        original = [b - a for a, b in zip(sizes, sizes[1:])]
        assert original == layers(polys, h, p, r)
        if h:
            columns.append(sizes[-1] - previous)
        previous = sizes[-1]
        group = {x for x in ideal if not any(x[:h])}
        # Modulo u^(n+1), J_h has modulus choices of its last coefficient.
        # Its intersection with uM is uJ_(h-1), counted already at depth n.
        if h:
            assert logp(modulus * len(group) // last_size, p) == columns[-1]
        last_size = len(group)
        intersections.append(generators(group, n, modulus))

    # Build the actual reweighted ideal. The term i=n contributes v^(qn),
    # so truncation at qn is exact. Compute every quotient anew.
    comparisons = 0
    for q in range(d + 1):
        polys_q = []
        for i, gens in enumerate(intersections):
            for x in gens:
                y = [0] * (q * n)
                for j in range(i, n):
                    index = d * (j - i) + q * i
                    if index < len(y):
                        y[index] = x[j]
                if any(y):
                    polys_q.append(tuple(y))
        previous = 0
        for h in range(1, q * n + 1):
            counts = layers(polys_q, h, p, r)
            assert sum(counts) - previous == columns[(h - 1) // q]
            previous = sum(counts)
            comparisons += 1
        if q == d:
            assert counts == [d * a for a in original]
    return comparisons


cases = [(2, 2, 5, [(2, 0, 1)]), (2, 3, 5, [(4, 2)]),
         (2, 3, 5, [(4, 2, 1), (0, 0, 0, 2)]),
         (3, 2, 4, [(3, 1)]), (3, 2, 4, [(0, 3, 0, 1)])]
tests = [check(p, r, n, polys, d) for p, r, n, polys in cases
         for d in (2, 3, 5) if d != p]
print('Ideals over Z/4, Z/8 and Z/9:', len(cases))
print('Tame interpolation grids:', len(tests))
print('Successive v-layer lengths checked by p-primary Smith reduction:', sum(tests))
