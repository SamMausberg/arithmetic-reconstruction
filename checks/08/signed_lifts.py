"""Check the finite lift test for Q(i) and Q(sqrt(2)), using S={2}.

The input is the action on roots of an S-unit basis. Only elementary
binary arithmetic is needed once the actions in README.md are known.
The low bit is the first coordinate, with coset transposition acting
by interchanging the two bits. A signed generator is (mask, swap).
"""
from itertools import product
from collections import Counter


def permute(mask, swap):
    return ((mask & 1) << 1) | (mask >> 1) if swap else mask


def combine(a, b):
    x, s = a
    y, t = b
    return x ^ permute(y, s), s ^ t


def closure(gens):
    seen = {(0, 0)}
    stack = [(0, 0)]
    while stack:
        g = stack.pop()
        for h in gens:
            v = combine(g, h)
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return frozenset(seen)


def projection_groups():
    # Every possible signed group onto the two-letter quotient.
    groups = set()
    for h in range(4):
        for subset in range(16):
            gens = [(h, 1)]+[(i, 0) for i in range(4) if subset >> i & 1]
            groups.add(closure(gens))
    return groups


def kind(E):
    if len(E) == 2:
        return 'C2'
    if len(E) == 8:
        return 'D8'
    assert len(E) == 4
    return 'C4' if (1, 1) in E else 'V4'


def exact_image(basis, coeff):
    gens = []
    for i, masks in enumerate(zip(*basis)):
        value = 0
        for bit, mask in zip(coeff, masks):
            if bit:
                value ^= mask
        gens.append((value, int(i == 0)))
    return closure(gens)


def conjugated(E, v):
    return {(w ^ v ^ permute(v, s), s) for w, s in E}


def test_equations(basis, E):
    A = {w for w, swap in E if not swap}
    c = min(w for w, swap in E if swap)
    solutions = set()
    for x in product((0, 1), repeat=len(basis)):
        for v in range(4):
            ok = True
            for i in range(len(basis[0])):
                lhs = (v ^ permute(v, 1) ^ c) if i == 0 else 0
                for j, bit in enumerate(x):
                    if bit:
                        lhs ^= basis[j][i]
                if lhs not in A:
                    ok = False
                    break
            if ok:
                solutions.add(x)
    return solutions


def check(field, basis, expected):
    coeffs = list(product((0, 1), repeat=len(basis)))
    images = {x: exact_image(basis, x) for x in coeffs}
    counts = Counter(kind(E) for E in images.values())
    assert counts == Counter(expected)
    for E in projection_groups():
        linear = test_equations(basis, E)
        direct = {x for x, F in images.items() if any(conjugated(F, v) <= E for v in range(4))}
        assert linear == direct
        if kind(E) == 'C4':
            assert all(kind(images[x]) == 'C4' for x in linear)
    print(field, 'S-unit classes by exact image', dict(sorted(counts.items())))


if __name__ == '__main__':
    assert len(projection_groups()) == 5
    check('Q(i)', [(0, 3, 0), (0, 2, 3)], {'C2': 1, 'V4': 1, 'D8': 2})
    check('Q(sqrt(2))', [(0, 3, 0, 0), (1, 2, 3, 0), (0, 2, 0, 3)],
          {'C2': 1, 'V4': 1, 'D8': 4, 'C4': 2})
