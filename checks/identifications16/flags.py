"""Independent finite checks for What every flag can miss. Python 3.9+, stdlib."""

from itertools import combinations, permutations, product


def sign(i):
    return -1 if i % 2 else 1


def add(out, v, a=1, p=None):
    """Sparse out += a*v, over Z or F_p."""
    for j, x in v.items():
        z = out.get(j, 0) + a * x
        if p:
            z %= p
        if z:
            out[j] = z
        else:
            out.pop(j, None)
    return out


def apply(matrix, v):
    out = {}
    for c, a in v.items():
        add(out, matrix[c], a)
    return out


def rank(cols, p):
    pivots = {}
    for col in cols:
        v = add({}, col, p=p)
        while v:
            k = min(v)
            if k not in pivots:
                pivots[k] = add({}, v, pow(v[k], -1, p), p)
                break
            add(v, pivots[k], -v[k], p)
    return len(pivots)


def reduce_symbol(B, e, degrees):
    """[B,a] with B in increasing order, rewritten in slots through e."""
    if e in B:
        return {B: 1}
    out = {}

    def cone(F, s):
        T = tuple(sorted((e,) + F))
        add(out, {T: s * sign(T.index(e))})

    if len(B) + 1 in degrees:  # identity in the two-term complex
        cone(B, 1)
    for i in range(len(B)):    # the empty face is needed for a vertex
        cone(B[:i] + B[i + 1:], sign(i))
    return out


def check_complex(k, degrees, quotient):
    """Compute both sides and the comparison for one stalk or identity disk."""
    I = tuple(range(k))
    basis = {r: [] for r in range(k + 2)}
    d = {r: {} for r in range(k + 1)}
    compare = {r: {} for r in range(k + 2)}

    def vertex(S):
        return next(i for i in I if i not in S) if quotient else S[0]

    def project(S, B):
        red = reduce_symbol(B, vertex(S), degrees)
        return {(S, T): x for T, x in red.items() if not quotient or set(S) <= set(T)}

    for r in range(1, k + 1):
        for S in combinations(I, r - int(quotient)):
            e = vertex(S)
            for size in degrees:
                for B in combinations(I if quotient else S, size):
                    if e in B and (not quotient or set(S) <= set(B)):
                        basis[r].append((S, B))
            if r in degrees:
                if not quotient:
                    add(compare[r], project(S, S))
                elif S == I[:r-1]:
                    add(compare[r], project(S, I[:r]), sign(r - 1))

    for r in range(1, k + 1):
        targets = set(basis[r + 1])
        assert compare[r].keys() <= set(basis[r])
        for S, B in basis[r]:
            col = {}
            if r < k:
                for i in I:
                    if i in S:
                        continue
                    U = tuple(sorted(S + (i,)))
                    add(col, project(U, B), sign(U.index(i)))
            assert col.keys() <= targets
            d[r][S, B] = col

    for r in range(1, k + 1):
        if r < k:
            assert all(not apply(d[r + 1], col) for col in d[r].values())
        expected = compare[r + 1] if r in degrees else {}
        assert apply(d[r], compare[r]) == expected
    for p in (2, 3, 5):
        ranks = [rank(d[r].values(), p) for r in range(k + 1)]
        for r in range(1, k + 1):
            h = len(basis[r]) - ranks[r - 1] - ranks[r]
            assert h == int(degrees == (r,))
            if h:
                assert rank([*d[r - 1].values(), compare[r]], p) == ranks[r - 1] + 1


def check_all_edges():
    """Produce the integral projection for every order of the six edges."""
    edges = tuple(combinations(range(4), 2))
    boundary = {(a, b): {a: -1, b: 1} for a, b in edges}
    triangles = [{(b, c): 1, (a, c): -1, (a, b): 1}
                 for a, b, c in combinations(range(4), 3)]
    trees = set()
    count = 0
    for order in permutations(edges):
        count += 1
        proj, pivots = {}, {}
        for edge in order:
            v, rem = boundary[edge].copy(), {edge: 1}
            while v:
                j = min(v)
                if j not in pivots:
                    assert abs(v[j]) == 1
                    pivots[j] = (add({}, v, v[j]), add({}, rem, v[j]))
                    proj[edge] = {edge: 1}
                    break
                u, path = pivots[j]
                add(rem, path, -v[j])
                add(v, u, -v[j])
            else:
                proj[edge] = add({edge: 1}, rem, -1)
            assert all(order.index(i) <= order.index(edge) for i in proj[edge])
        tree = frozenset(i for v in proj.values() for i in v)
        assert len(tree) == 3
        trees.add(tree)
        for edge, col in proj.items():
            assert apply(proj, col) == col
            assert apply(boundary, col) == boundary[edge]
        assert all(not apply(proj, t) for t in triangles)
    assert len(trees) == 16 and count == 720
    print("Edge flags: 720 orders, 16 tree complements, integral identities verified.")


def check_flags(p):
    """Enumerate possible invertible edge maps on either face in dimension n=1."""
    triples = tuple(product(range(p), repeat=3))
    gl = []
    for rows in product(triples, repeat=3):
        if rank([dict(enumerate(row)) for row in rows], p) == 3:
            gl.append(rows)

    def overlap(rows):
        return tuple(x + (0,) for x in rows[1:]) == tuple((0,) + x for x in rows[:2])

    right = [b for b in gl if overlap(b)]
    left = [b for b in gl if overlap(tuple(zip(*b)))]
    assert len(right) == len(left) == p - 1

    def shear(x, y):
        return ((1, x, y), (0, 1, 0), (0, 0, 1))

    def matmul(a, b):
        return tuple(tuple(sum(u * v for u, v in zip(row, col)) % p
                           for col in zip(*b)) for row in a)

    count = 0
    for x, y, s, t in product(range(p), repeat=4):
        n = sum(matmul(b, shear(x, y)) == matmul(shear(s, t), c)
                for b, c in product(right, left))
        assert n == (p - 1) * ((x, y) == (s, t))
        count += 1
    print(f"Shared edge over F_{p}: {len(gl)} invertible maps, {count} ordered pairs of gluings.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    cases = 0
    for k in range(2, 7):
        for q in (False, True):
            for length in (1, 2):
                for r in range(1, k + 2 - length):
                    check_complex(k, tuple(range(r, r + length)), q)
                    cases += 1
    print(f"Simplex: {cases} comparisons for k=2..6, d² and chain identities over Z,")
    print("cohomology isomorphisms over F_2, F_3 and F_5 on all stalks and identity disks.")
    check_all_edges()
    for prime in (2, 3):
        check_flags(prime)
