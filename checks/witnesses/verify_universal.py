#!/usr/bin/env python3
"""Generate a graph and verify integer factors witnessing rank 8N+1 over all fields.

Run with Python 3.10 or newer without -O. No dependencies. Pass --dump FILE to
write the graph as JSON. Vertices have zero-based indices in the listed order,
and edges are exactly the distinct pairs absent from the nonedges list.
"""
import argparse
from itertools import combinations, permutations
import json


def scalar_frame():
    """25 integer rank-one idempotents in dimension 3."""
    e = {i: tuple(int(t == i) for t in [1, 2, 3]) for i in [1, 2, 3]}
    one = (1, 1, 1)

    def plus(x, y):
        return tuple(a+b for a, b in zip(x, y))

    def minus(x, y):
        return tuple(a-b for a, b in zip(x, y))

    def scalar(x, y):
        return sum(a*b for a, b in zip(x, y))

    labels = {'U': ((1, 1, -1), one)}
    for i in e:
        labels[f'P{i}'] = (e[i], e[i])
        labels[f'B{i}'] = (e[i], one)
    for i, j, k in permutations(e):
        labels[f'R{i}{j}'] = (e[i], plus(e[i], e[j]))
        labels[f'C{i}{j}'] = (minus(e[i], e[j]), e[i])
        labels[f'T{i}{j}'] = (minus(e[i], e[j]), plus(e[i], e[k]))

    assert len(labels) == 25 and len(set(labels.values())) == 25
    assert all(scalar(x, l) == 1 for x, l in labels.values())

    def orth(name, other):
        x, l = labels[name]
        y, u = labels[other]
        return scalar(l, y) == 0 and scalar(u, x) == 0

    pairs = [(a, b) for a, b in combinations(sorted(labels), 2) if orth(a, b)]
    # Verify all context and product identities used by the frame lemma.
    for i, j, k in permutations(e):
        contexts = [
            [f'P{k}', f'R{i}{j}', f'C{j}{i}'],
            [f'B{i}', f'C{j}{i}', f'C{k}{i}'],
            [f'T{i}{j}', f'B{j}', f'C{k}{i}'],
            ['U', 'T31', 'T32'],
        ]
        for triple in contexts:
            assert all(orth(a, b) for a, b in combinations(triple, 2))
        for left, right in [
            ([f'R{i}{j}', f'P{i}'], [f'R{k}{j}', f'P{k}']),
            ([f'B{i}', f'R{i}{k}'], [f'T{k}{i}', f'C{k}{i}']),
        ]:
            assert all(orth(a, b) for a in left for b in right)
    return labels, pairs


TESTS = [(x, '1', x) for x in 'ACTD'] + [('1', x, x) for x in 'ACTD'] + [
    ('A', 'A', 'D'), ('A', 'T', 'E'), ('T', 'D', 'E'),
    ('C', 'D', 'H'), ('D', 'C', 'H'), ('A', 'C', 'F'),
    ('C', 'A', 'G'), ('G', '1', 'G'), ('G', 'R', 'F'),
]
PAIRS = [(0, 1), (1, 2), (0, 2)]


def permutations_for_size(n):
    """Identity references. A,T,C fix one place per half outside the cycle for odd n."""
    m = 2*n
    active_half = n - n % 2
    active = [h*n+s for h in range(2) for s in range(active_half)]
    place = {s: i for i, s in enumerate(active)}
    length = len(active)

    def compose(b, a):
        return tuple(b[s] for s in a)

    def perm(fn):
        values = tuple(fn(s) for s in range(m))
        assert sorted(values) == list(range(m))
        return values

    def on_cycle(fn):
        return perm(lambda s: active[fn(place[s])] if s in place else s)

    a = on_cycle(lambda s: (s + 1) % length)
    c = on_cycle(lambda s: s if s % 2 else (s + active_half) % length)
    t = on_cycle(lambda s: 2*(s % active_half) + s//active_half)
    d = compose(a, a)
    return {
        '1': perm(lambda s: s), 'A': a, 'C': c, 'T': t, 'D': d,
        'R': perm(lambda s: (s+n) % m),
        'E': compose(t, a), 'F': compose(c, a),
        'G': compose(a, c), 'H': compose(d, c),
    }


def dot(x, y):
    # Sparse integer vectors. No modular reduction.
    return sum(c*y.get(i, 0) for i, c in x.items())


def check(n):
    assert n >= 1
    m = 2*n
    spare = 4*m
    labels, frame_pairs = scalar_frame()
    factors = {}
    forbidden = set()

    def add(name, terms):
        assert name not in factors
        factors[name] = list(terms)
        assert len(factors[name]) == n
        return name

    def ban(a, b):
        assert a != b
        forbidden.add(tuple(sorted((a, b))))

    def position(i, s):
        return i*m+s

    def anchor(i, h):
        def factors_on_axis():
            for s in range(n):
                e = {position(i, h*n+s): 1}
                yield e, e
        return add(f'w{i}.{h}', factors_on_axis())

    arms = [[anchor(i, h) for h in range(2)] for i in range(4)]
    anchors = [a for pair in arms for a in pair]
    for pair in combinations(anchors, 2):
        ban(*pair)

    operators = permutations_for_size(n)
    wires = sorted({(i, j, x) for test in TESTS for (i, j), x in zip(PAIRS, test)})
    assert len(TESTS) == 17 and len(wires) == 20

    # At a failed test let c-ba=t f. Modify the column for c by -f and
    # the row for b by b^{-1}t. Both use the same spare coordinate.
    image_extra = {}
    form_extra = {}
    tests_extra = {}
    for test in TESTS:
        a, b, c = (operators[w] for w in test)
        off = [s for s in range(m) if b[a[s]] != c[s]]
        if not off:
            continue
        assert test in [('T', 'D', 'E'), ('G', 'R', 'F')]
        assert test != ('G', 'R', 'F') or n % 2
        assert len(off) == 2
        u, v = off
        assert c[u] == b[a[v]] and c[v] == b[a[u]]
        tests_extra[test] = {u: 1, v: -1}
        image_extra[0, 2, test[2]] = {u: -1, v: 1}
        form_extra[1, 2, test[1]] = {a[u]: -1, a[v]: 1}
    assert set(image_extra).isdisjoint(form_extra)
    assert tests_extra

    def frame(name, wire, groups, signed_places, offset):
        image = {f'P{i+1}': group for i, group in enumerate(groups)}
        outside = set(anchors) - set(sum(groups, []))
        for label, (x, l) in sorted(labels.items()):
            if label in image:
                continue
            group = []
            for half in range(len(groups[0])):
                terms = []
                for u in range(half*n, (half+1)*n):
                    coords = signed_places(u)
                    def vector(coefficients):
                        return {p: sign*c for (p, sign), c in zip(coords, coefficients) if c}
                    column, row = vector(x), vector(l)
                    if label == 'U':
                        if u+offset in image_extra.get(wire, {}):
                            column[spare] = image_extra[wire][u+offset]
                        if u+offset in form_extra.get(wire, {}):
                            row[spare] = form_extra[wire][u+offset]
                    terms.append((column, row))
                vertex = add(f'{name}:{label}:{half}', terms)
                group.append(vertex)
                for w in outside:
                    ban(vertex, w)
            for pair in combinations(group, 2):
                ban(*pair)
            image[label] = group
        for left, right in frame_pairs:
            for u in image[left]:
                for v in image[right]:
                    ban(u, v)
        return image['U']

    selectors = {}
    for wire in wires:
        i, j, x = wire
        name = f'{i}{j}.{x}'
        if (i, j) == (1, 2) and x in ('1', 'R'):
            group = []
            for h in range(2):
                k = h ^ int(x == 'R')
                group.extend(frame(
                    f'{name}.part{h}', wire,
                    [[arms[i][h]], [arms[3][0]], [arms[j][k]]],
                    lambda s: ((position(i, h*n+s), 1), (position(3, s), 1),
                               (position(j, k*n+s), -1)), h*n
                ))
        elif (i, j) == (0, 2):
            group = frame(
                name, wire, [arms[i], arms[j], arms[3]],
                lambda s: ((position(i, s), 1), (position(j, operators[x][s]), -1),
                           (position(3, s), -1)), 0
            )
        else:
            group = frame(
                name, wire, [arms[i], arms[3], arms[j]],
                lambda s: ((position(i, s), 1), (position(3, s), 1),
                           (position(j, operators[x][s]), -1)), 0
            )
        assert len(group) == 2
        selectors[wire] = group

    for test in TESTS:
        a, b, c = (operators[w] for w in test)
        terms = []
        for s in range(m):
            column = {position(0, s): 1, position(1, a[s]): 1, position(2, c[s]): 1}
            row = {position(0, s): 1, position(1, a[s]): -1, position(2, b[a[s]]): 1}
            if s in tests_extra.get(test, {}):
                column[spare] = row[spare] = tests_extra[test][s]
            terms.append((column, row))
        names = [add(f'test.{"".join(test)}.{h}', terms[h*n:(h+1)*n]) for h in range(2)]
        ban(*names)
        for u in names:
            for v in arms[3]:
                ban(u, v)
            for (i, j), letter in zip(PAIRS, test):
                for v in selectors[i, j, letter]:
                    ban(u, v)

    # Each pair (x,l) stores a column of Q and the corresponding row of P.
    # Check every specified entry of P Q over the integers.
    for name, group in factors.items():
        for i, (_, l) in enumerate(group):
            for j, (x, _) in enumerate(group):
                assert dot(l, x) == int(i == j), ('diagonal', name, i, j)
    for a, b in forbidden:
        for x, l in factors[a]:
            for y, u in factors[b]:
                assert not dot(l, y) and not dot(u, x), ('nonedge', a, b)

    # Each factor has a unimodular minor of order 8N+1. All but its last
    # direction come from the anchors. The spare coefficient is a unit.
    for side in (0, 1):
        assert [z[side] for a in anchors for z in factors[a]] == [{i: 1} for i in range(spare)]
        assert any(abs(z[side].get(spare, 0)) == 1 for group in factors.values() for z in group)
    names = sorted(factors)
    ids = {label: i for i, label in enumerate(names)}
    nonedges = sorted((ids[a], ids[b]) for a, b in forbidden)
    order = len(names)
    print(f'N={n}, vertices={order}, edges={order*(order-1)//2-len(nonedges)}, '
          f'nonedges={len(nonedges)}, rank={spare+1} over every field')
    return {'vertices': names, 'nonedges': nonedges}


def main():
    if not __debug__:
        raise SystemExit('Run without -O so the verification checks execute.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('N', type=int, nargs='*', default=[1, 2, 3, 4, 5, 8])
    parser.add_argument('--dump')
    args = parser.parse_args()
    expected = None
    for n in args.N:
        graph = check(n)
        if expected is not None:
            assert graph == expected
        expected = graph
    if args.dump:
        with open(args.dump, 'w', encoding='utf8') as out:
            json.dump(expected, out, separators=(',', ':'))
            out.write('\n')


if __name__ == '__main__':
    main()
