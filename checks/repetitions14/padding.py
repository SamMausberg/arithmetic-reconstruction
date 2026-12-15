"""Compare both paddings and forced-arc contraction with exhaustive tour counts."""
from itertools import permutations, product


def count(vertices, edges):
    root = min(vertices)
    result = 0
    for order in permutations(sorted(vertices - {root})):
        result += all((u, v) in edges for u, v in zip((root,) + order, order + (root,)))
    return result


def contract(vertices, edges, expected):
    excess = len(edges) - len(vertices)
    while len(vertices) > 2:
        out = {i: [j for u, j in edges if u == i] for i in vertices}
        if not all(out.values()):
            assert expected == 0
            return
        forced = [i for i, outs in out.items() if len(outs) == 1]
        if not forced:
            assert len(vertices) <= excess and len(edges) <= 2 * excess
            return
        i = min(forced)
        j, = out[i]
        # Keep the name of the tail and the exits of the head.
        vertices = vertices - {j}
        edges = {(i if u == j else u, v) for u, v in edges
                 if u != i and v != j and (u, v) != (j, i)}
        assert len(edges) - len(vertices) <= excess
        assert count(vertices, edges) == expected


def check(n):
    vertices = set(range(n))
    choices = list(permutations(range(n), 2))
    for bits in range(1 << len(choices)):
        edges = {e for i, e in enumerate(choices) if bits >> i & 1}
        tours = count(vertices, edges)
        contract(vertices, edges, tours)
        # Replace vertex 0 by a block of four. There are two internal
        # orders in a complete block and just one along the path.
        block = [0, n, n + 1, n + 2]
        outer = {(u if u else block[-1], v) for u, v in edges}
        bigger = set(range(n + 3))
        sparse = outer | set(zip(block, block[1:]))
        dense = outer | set(product(block, repeat=2))
        assert len(sparse) - len(bigger) == len(edges) - n
        assert len(bigger)**2 - len(dense) <= 2*n*len(bigger)
        assert count(bigger, sparse) == tours
        assert count(bigger, dense) == 2*tours
    return 1 << len(choices)


if __name__ == "__main__":
    print(sum(map(check, range(2, 5))), "loopless digraphs of orders two through four")
    print("Forced contractions preserve tour counts. Path and complete blocks have factors 1 and 2.")
