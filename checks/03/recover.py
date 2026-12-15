"""Finite, anonymous implication orders for the reconstruction experiment."""
from random import Random
from implications import characteristic, demands


def anonymous_order(q, R, scalar=True, seed=28081):
    tests = [(kind, g, r) for kind in ('M', 'S') for g in (1, 2, 3, 5, 7) for r in range(1, R+1)]
    if scalar:
        tests += [('C', 1, h) for h in range(1, R+1)]
    parts = {demands(q, test) for test in tests}
    parts.discard(frozenset())
    # Extract the join-irreducibles of the finite union closure without listing that closure.
    nodes = [a for a in parts if a != frozenset().union(*(b for b in parts if b < a))]
    nodes.sort(key=lambda a: sorted(a))
    Random(seed).shuffle(nodes)
    return [frozenset(j for j, b in enumerate(nodes) if b < a) for a in nodes]


def decode(lower):
    """The only input is the strict order on anonymous join-irreducibles."""
    ids = set(range(len(lower)))
    covers = [0] * len(lower)
    for row in lower:
        for i in row.difference(*(lower[j] for j in row)):
            covers[i] += 1
    core = {i for i in ids if covers[i] >= 4}
    atoms = {i for i in core if not lower[i] & core}
    if len(atoms) != 2:
        raise ValueError('expected two minimal core elements')
    mixed = [i for i in core if atoms <= lower[i]]
    if not mixed:
        return None, None
    p = min(len(lower[i] & core) for i in mixed)
    for i in sorted(mixed, key=lambda i: len(lower[i] & core)):
        depth = len(lower[i] & core)
        if len(lower[i] - core) < depth - 1:
            return p, depth
    return p, None


def verify():
    fields = [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 49, 64]
    for q in fields:
        p = characteristic(q)
        a = anonymous_order(q, q+1, True, q**2)
        assert decode(a) == (p, q)
        assert decode(anonymous_order(q, q, True, 314159+q))[1] is None
        b = anonymous_order(q, q+1, False, 13*q)
        assert decode(b)[0] == p
        assert b == anonymous_order(p, q+1, False, 13*q)
        print(f'q={q:2}  R={q+1:2}  irreducibles={len(a):3}  decoded={decode(a)}')
    print('All anonymous finite reconstructions passed, including one-step-short checks.')
    for p, x, y in [(2, 4, 8), (3, 9, 27), (5, 25, 125)]:
        assert anonymous_order(x, x) == anonymous_order(y, x)
        assert anonymous_order(x, x+1) != anonymous_order(y, x+1)
        print(f'F_{x} and F_{y} agree through R={x} and separate at R={x+1}.')


if __name__ == '__main__':
    verify()
