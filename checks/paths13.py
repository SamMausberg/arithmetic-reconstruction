"""Reachability among fair events, and the cost of a common neighbour."""
from itertools import combinations
for l in range(3,7):
    universe = (1 << (2*l)) - 1
    events = [sum(1 << i for i in s) for s in combinations(range(2*l), l)]
    initial = events[0]
    adjacency = []
    for a in events:
        assert universe ^ a in events
        adjacent = []
        for b in events:
            missed = (universe ^ (a | b)).bit_count()
            assert 2 * missed == 2 * l - (a ^ b).bit_count()
            if missed >= l - 1:
                adjacent.append(b)
        adjacency.append(adjacent)
    lookup = dict(zip(events,adjacency))
    reachable = {initial}
    for step in range(l+1):
        ideal = {a for a in events if (a^initial).bit_count() <= 2*step}
        assert reachable == ideal
        reachable = {b for a in reachable for b in lookup[a]}
    print(2*l, "slots,", len(events), "events,",len(events)**2,
          "pairs, all path distances exact")

