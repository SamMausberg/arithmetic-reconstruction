"""Finite checks of the induced tables and the full three-part port construction.

Run with Python 3, without dependencies. The exact-cover solver receives
triples, never Boolean clauses. Addresses and requests remain free unless
explicitly pinned by deleting a choice in the matching instance.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product


def dot(x, y):
    return sum(u * v for u, v in zip(x, y))


def minus(x, y):
    return tuple(u - v for u, v in zip(x, y))


def distance(x, y):
    z = minus(x, y)
    return dot(z, z)


def tables(d):
    """Use an exact distance shell. The width is zero, so no syndrome is needed."""
    points = list(product(range(3), repeat=3))
    classes = defaultdict(list)
    allowed = set()
    for entry in product(points, repeat=d):
        if not all(distance(x, y) == 2 for x, y in combinations(entry, 2)):
            continue
        allowed.add(entry)
        x = entry[0]
        diff = tuple(minus(y, x) for y in entry[1:])
        classes[diff, tuple(dot(x, u) for u in diff)].append(entry)
    pairs = []
    for cls in classes.values():
        assert all(len(set(column)) == len(cls) for column in zip(*cls))
        assert set(product(*zip(*cls))) & allowed == set(cls)
        pairs.extend(zip(cls[::2], cls[1::2]))
    print(f"d={d}, 27 points per part: {len(allowed)} entries, "
          f"{len(classes)} induced classes, {len(pairs)} full runs of size two")
    return pairs


def fixed_graph(runs):
    """Read two addressable two-bit lists with overlapping endpoints.

    A, U, V are the address and request bits. The four selected bits
    are (not A and U), (not A and V), (A and U), (A and V).
    """
    clauses = []
    nvars = 0

    def var():
        nonlocal nvars
        nvars += 1
        return nvars

    def conjunction(x, y):
        z, a, b, c = (var() for _ in range(4))
        clauses.extend([(-x, z, a), (-y, z, b), (a, b, c)])
        return z

    address, u, v = var(), var(), var()
    for x in (address, u, v):
        clauses.append((x, -x))
    requests = defaultdict(list)
    for run, flag in zip(runs, (-address, address)):
        for entry, bit in zip(run, (u, v)):
            selected = conjunction(flag, bit)
            for position in enumerate(entry):
                requests[position].append(selected)
    mark = {}
    for position, terms in requests.items():
        z = var()
        clauses.extend([(z, -z), (-z, *terms)])
        mark[z] = position

    vertices = [set() for _ in range(3)]
    triples = set()

    def vertex(part):
        x = sum(map(len, vertices))
        vertices[part].add(x)
        return x

    def edge(*triple):
        assert len(set(triple)) == 3
        assert all(len(set(triple) & part) == 1 for part in vertices)
        t = sum(1 << x for x in triple)
        assert t not in triples
        triples.add(t)
        return t

    def occurrence():
        # A, B, token recording false, token recording true
        return vertex(0), vertex(1), vertex(2), vertex(2)

    occurrences = defaultdict(list)
    tokens = []
    for clause in clauses:
        row = []
        for lit in clause:
            a, b, f, t = occurrence()
            occurrences[abs(lit)].append((a, b, f, t))
            row.append((f, t) if lit > 0 else (t, f))
        tokens.append(row)

    def add_pair(choices):
        a, b = vertex(0), vertex(1)
        for token in choices:
            edge(a, b, token)

    for row in tokens:
        add_pair([t for f, t in row])
        for left, right in zip(row, row[1:]):
            add_pair([left[0], right[0]])

    ports = {}
    choices = {}
    for x, occ in occurrences.items():
        for i, (a, b, f, t) in enumerate(occ):
            false_edge = edge(a, b, t)
            true_nodes = (a, occ[(i + 1) % len(occ)][1], f)
            if x in mark and i == 0:
                ring = [vertex(j % 3) for j in range(6)]
                port = [vertex(j) for j in range(3)]
                pos = mark[x]
                for shift in range(3):
                    ports[pos, shift] = port[(pos[0] + shift) % 3]
                for j in range(6):
                    endpoint = port if j % 2 else true_nodes
                    edge(ring[j], ring[(j + 1) % 6], endpoint[(j + 2) % 3])
            else:
                true_edge = edge(*true_nodes)
                if x in (address, u, v) and i == 0:
                    choices[x] = false_edge, true_edge

    variable = []
    for run in runs:
        for entry in run:
            for shift in range(3):
                t = edge(*(ports[pos, shift] for pos in enumerate(entry)))
                if shift == 0:
                    variable.append(t)

    assert len(set(map(len, vertices))) == 1
    print(f"Two runs, {len(mark)} marks, {len(vertices[0])} vertices per part, "
          f"{len(triples)} possible triples")
    return (3 * len(vertices[0]), triples, variable,
            [choices[x] for x in (address, u, v)])


def exact_cover(nvertices, edges):
    by_vertex = [[] for _ in range(nvertices)]
    for e in edges:
        rest = e
        while rest:
            bit = rest & -rest
            by_vertex[bit.bit_length() - 1].append(e)
            rest ^= bit
    order = sorted(range(nvertices), key=lambda v: len(by_vertex[v]))

    @lru_cache(None)
    def count(free):
        if not free:
            return 1
        options = None
        for v in order:
            if (free >> v) & 1:
                avail = [e for e in by_vertex[v] if e & free == e]
                if not avail:
                    return 0
                if len(avail) == 1:
                    return count(free ^ avail[0])
                if options is None or len(avail) < len(options):
                    options = avail
        return sum(count(free ^ e) for e in options)

    return count((1 << nvertices) - 1)


def check():
    tables(2)
    pairs = tables(3)
    # Require a shared vertex, so the two possible readings really interact.
    runs = max(combinations(pairs, 2),
               key=lambda pq: sum(len(set(a) & set(b))
                                  for a, b in zip(zip(*pq[0]), zip(*pq[1]))))
    nv, edges, variable, choices = fixed_graph(runs)
    assert len(variable) == 4
    tested = accepted = 0
    for word in product((0, 1), repeat=4):
        available = edges - {e for b, e in zip(word, variable) if not b}
        predicted = 0
        for a, u, v in product((0, 1), repeat=3):
            pins = {pair[1 - bit] for pair, bit in zip(choices, (a, u, v))}
            expected = int(u <= word[2 * a] and v <= word[2 * a + 1])
            assert exact_cover(nv, available - pins) == expected
            predicted += expected
            tested += 1
        assert exact_cover(nv, available) == predicted
        accepted += predicted
    print(f"{tested} pinned counts and 16 unpinned sums agree, "
          f"with {accepted} perfect matchings across all 16 free tables")


if __name__ == "__main__":
    check()
