"""Exercise every triangle-free edge set and orientation of each missing pair on at most five readers."""
from itertools import combinations, product

for vertex_count in range(1, 6):
    vertices = tuple(range(vertex_count))
    pairs = tuple(combinations(vertices, 2))
    graph_count = 0
    subset_count = 0
    for settings in product((0, 1, 2), repeat=len(pairs)):
        edges = {pair for pair, setting in zip(pairs, settings) if setting == 0}
        if any(all(pair in edges for pair in combinations(triple, 2)) for triple in combinations(vertices, 3)):
            continue
        graph_count += 1
        outgoing = [set() for vertex in vertices]
        for (i, j), setting in zip(pairs, settings):
            if setting == 1:
                outgoing[i].add(j)
            elif setting == 2:
                outgoing[j].add(i)
        for mask in range(1, 2 ** vertex_count):
            subset_count += 1
            readers = {i for i in vertices if mask >> i & 1}
            clique = {i for i in readers if not (outgoing[i] & readers)}
            assert len(clique) <= 2
            uncharged = sorted(readers - clique)
            if not clique:
                uncharged.pop()
            main_edges = list(combinations(sorted(clique), 2))
            assert all(pair in edges for pair in main_edges)
            directed = [(i, min(outgoing[i] & readers)) for i in uncharged]
            assert len(directed) + len(main_edges) == len(readers)-1
            payers = [x for edge in main_edges for x in edge] + [i for i, _ in directed]
            assert len(payers) == len(set(payers))
    print(vertex_count, graph_count, subset_count)
