"""Finite checks for What a proof puts within reach. Python 3.10+, no packages."""

from fractions import Fraction
from itertools import combinations, pairwise, product
from math import inf


def union(values):
    result = 0
    for value in values:
        result |= value
    return result


def subset(a, b):
    return a | b == b


def rules(n):
    """Return all normalized rules as bit masks of their premises and heads."""
    return [(a, b) for a in range(2**n) for b in range(1, 2**n) if not a & b]


def presentations(n, costs):
    """Each bit of an integer describes one system. Choose any subset of the rule list."""
    assert len(costs) == len(rules(n))
    total = 1 << len(costs)
    all_cases = (1 << total) - 1
    edges = []
    for i, ((a, b), c) in enumerate(zip(rules(n), costs)):
        # The i-th membership bit alternates blocks of 2**i zeros and ones.
        block = 1 << i
        active = (all_cases // ((1 << block) + 1)) << block
        edges.append((a, b, c, active))
    return total, edges


def two_facts():
    """Allow each rule to be missing, cost one or cost two."""
    choices = list(product((None, 1, 2), repeat=len(rules(2))))
    edges = []
    for i, (a, b) in enumerate(rules(2)):
        for c in (1, 2):
            active = sum(1 << j for j, row in enumerate(choices) if row[i] == c)
            edges.append((a, b, c, active))
    return len(choices), edges


def shared(n, name, total, edges):
    """A row at budget t records all systems where the given cost is at most t."""
    full = (1 << total) - 1
    bound = n * max(c for _, _, c, _ in edges)
    levels = range(bound + 1)
    # Shared proofs have at most n useful steps. No finite shared optimum is lost.
    zero = tuple(full for _ in levels)
    impossible = tuple(0 for _ in levels)
    sets = range(2**n)
    facts = [1 << i for i in range(n)]

    def best(u, v):
        return tuple(x | y for x, y in zip(u, v))

    def plus(u, v):
        return tuple(union(u[j] & v[t - j] for j in range(t + 1)) for t in levels)

    def step(u, c, active):
        return (0,) * c + tuple(x & active for x in u[:-c])

    def cheaper(u, v):
        return union(x & ~y for x, y in zip(u, v))

    def table(enabled):
        # Independent shortest paths to exact inventory states. A transition
        # must grow the inventory, so numeric order is a topological order.
        answer = {}
        for start in sets:
            distance = [impossible] * len(sets)
            distance[start] = zero
            for a in sets:
                if not subset(start, a):
                    continue
                for p, h, c, active in enabled:
                    if subset(p, a) and not subset(h, a):
                        distance[a | h] = best(
                            distance[a | h], step(distance[a], c, active)
                        )
            for b in sets:
                cost = impossible
                for end in sets:
                    if subset(b, end):
                        cost = best(cost, distance[end])
                answer[start, b] = cost
        return answer

    joint = table(edges)
    retained = {}
    for a, b in rules(n):
        cost = joint[a, b]
        keep = cost[-1]
        for p in sets:
            if p != a and subset(p, a):
                keep &= cheaper(cost, joint[p, b])
        for c in sets:
            if not c or a & c:
                continue
            if b != c and subset(b, c):
                keep &= cheaper(cost, joint[a, c])
            if not subset(b, c):
                split = plus(joint[a, c], joint[a | c, b])
                assert not cheaper(split, cost)
                keep &= cheaper(cost, split)
        retained[a, b] = keep

    # Every retained row must already occur with exactly its intrinsic cost.
    canonical = []
    for a, b, c, active in edges:
        selected = active & retained[a, b]
        correct = joint[a, b][c] & ~joint[a, b][c - 1]
        assert not selected & ~correct
        canonical.append((a, b, c, selected))
    for a, b in rules(n):
        provided = union(z for p, h, _, z in canonical if (a, b) == (p, h))
        assert provided == retained[a, b]
    assert table(canonical) == joint

    for k in range(1, n + 1):
        allowed = full & ~union(z for _, h, _, z in edges if h.bit_count() > k)
        reconstructed = {}
        for a in reversed(sets):
            for b in sets:
                if subset(b, a) or b.bit_count() <= k:
                    value = joint[a, b]
                else:
                    value = impossible
                    for c in sets:
                        if c and not c & a and c.bit_count() <= k:
                            value = best(
                                value, plus(joint[a, c], reconstructed[a | c, b])
                            )
                reconstructed[a, b] = value
                assert not allowed & (
                    cheaper(value, joint[a, b]) | cheaper(joint[a, b], value)
                )

    # Check each price inequality for the capped witness at every integer
    # cap from one up to the maximum possible finite shared proof cost.
    for start in sets:
        for cap in range(1, bound + 1):
            price = {h: joint[start, h][:cap] + zero[cap:] for h in facts}
            for bought in sets:
                paid = zero
                for h in facts:
                    if bought & h:
                        paid = plus(paid, price[h])
                for h in facts:
                    assert not cheaper(plus(paid, joint[bought, h]), price[h])

    singleton = full & ~union(z for _, h, _, z in edges if h.bit_count() > 1)
    # For one conclusion compare the deletion and single-step tests directly.
    for a in sets:
        for h in facts:
            if a & h:
                continue
            q = joint[a, h]
            keep = q[-1]
            for g in facts:
                if a & g:
                    keep &= cheaper(q, joint[a ^ g, h])
                elif g != h:
                    keep &= cheaper(q, plus(joint[a, g], joint[a | g, h]))
            assert not singleton & (keep ^ retained[a, h])

    # A tree with no repeated label along a branch uses at most n rule levels.
    # Compute free-input probes for the single-head systems by tree height.
    probes = {}
    for start in sets:
        tree = {h: zero if h & start else impossible for h in facts}
        for _ in range(n):
            old = tree.copy()
            for a, h, c, active in edges:
                if h not in tree:
                    continue
                cost = zero
                for g in facts:
                    if g & a:
                        cost = plus(cost, old[g])
                tree[h] = best(tree[h], step(cost, c, active))
        for h in facts:
            probes[start, h] = tree[h]

    # Tree costs above the shared bound may be truncated, since a shortest
    # shared proof can implement each transition by one affordable rule.
    recovered = {}
    differs = 0
    for start in reversed(sets):
        for h in facts:
            value = probes[start, h]
            differs |= cheaper(joint[start, h], value)
            for g in facts:
                if not start & g and h != g:
                    value = best(value, plus(probes[start, g], recovered[start | g, h]))
            recovered[start, h] = value
            assert not singleton & (
                cheaper(value, joint[start, h]) | cheaper(joint[start, h], value)
            )
    count = sum(z.bit_count() for z in retained.values())
    print(f"{name}: {total} systems, {count} retained rule occurrences.")
    print(
        f"  Single-head systems: {singleton.bit_count()}, "
        f"free tree and shared costs differ in {(singleton & differs).bit_count()}."
    )


def hidden():
    """Compute visible joint costs independently in the expanded inventory."""

    def projected(edges, n):
        result = {}
        for start in range(4):
            distance = [inf] * (1 << n)
            distance[start] = 0
            for state, cost in enumerate(distance):
                if cost == inf:
                    continue
                for a, b, c in edges:
                    if subset(a, state):
                        distance[state | b] = min(distance[state | b], cost + c)
            for goal in range(4):
                result[start, goal] = min(
                    x for i, x in enumerate(distance) if subset(goal, i)
                )
        return result

    counts = {}
    for costs in product((None, 1, 2, 3), repeat=len(rules(2))):
        raw = [(a, b, c) for (a, b), c in zip(rules(2), costs) if c is not None]
        joint = projected(raw, 2)
        data = [(a, b, joint[a, b]) for a, b in rules(2) if joint[a, b] != inf]
        # Integer input makes every positive gap at least one. Units here
        # are 1 / (L+1), where L counts all outputs of finite entries.
        scale = 1 + sum(b.bit_count() for a, b, _ in data)
        expanded = []
        free = last = True
        for i, (a, b, c) in enumerate(data):
            goals = [g for g in (1, 2) if b & g]
            free &= all(joint[a | g, b] < c for g in goals)
            candidates = [g for g in goals if joint[a, b ^ g] < c]
            last &= bool(candidates)
            if candidates:
                designated = candidates[0]
                t = 1 << (i + 2)
                expanded.append((a, t, c * scale - len(goals)))
                expanded.extend((t, g, 1) for g in goals if g != designated)
                expanded.append((t | (b ^ designated), designated, 1))
        counts[free, last] = 1 + counts.get((free, last), 0)
        if free and last:
            assert all(c > 0 and b.bit_count() == 1 for a, b, c in expanded)
            assert projected(expanded, 2 + len(data)) == {
                k: v * scale for k, v in joint.items()
            }
    assert len(counts) == 4
    print(
        f"Hidden construction, two visible facts: {counts[True, True]} tables reproduced "
        f"among {sum(counts.values())} systems."
    )
    print(
        f"  Only free-goal test passes: {counts[True, False]}, "
        f"only last-goal test passes: {counts[False, True]}, neither: {counts[False, False]}."
    )


def envelope(lines):
    """Open pieces for the minimum of affine forms on the nonnegative ray."""
    lines = [(c, m) for c, m in lines if c < inf]
    if not lines:
        return set()
    cuts = {Fraction(0)}
    for (c, m), (d, n) in combinations(lines, 2):
        if m != n:
            crossing = Fraction(d - c, m - n)
            if crossing > 0:
                cuts.add(crossing)
    ordered = sorted(cuts) + [max(cuts) + 1]
    pieces = set()
    for a, b in pairwise(ordered):
        x = (a + b) / 2
        pieces.add(min(lines, key=lambda z: z[0] + z[1] * x))
    return pieces


def slopes():
    """Two possible heads. Each rule takes zero to three copies of the other fact."""
    yes = no = 0
    for t in product((1, 3, inf), repeat=8):
        costs = t[:4], t[4:]
        binary = fits = True
        threshold = []
        for a, b in (costs, costs[::-1]):
            # Omit the common purchase of the target. Its price can be arbitrarily
            # high. In a proper subtree we may buy the source or use its axiom.
            # If copies differ in that choice, a uniform choice is as cheap.
            lines = [(a[0], 0)]
            for m in (1, 2, 3):
                lines.extend([(a[m], m), (a[m] + m * b[0], 0)])
            pieces = envelope(lines)
            binary &= all(m <= 1 for _, m in pieces)
            absent = min(c for c, m in lines if m == 0)
            free = min(c for c, _ in lines)
            fits &= pieces == envelope([(absent, 0), (free, 1)])
            threshold.append((absent, free))
        for i, (absent, free) in enumerate(threshold):
            fits &= absent <= threshold[1 - i][0] + free
            # Sharing the source costs one purchase, regardless of multiplicity.
            original = min(costs[i][0], costs[1 - i][0] + min(costs[i][1:]))
            assert original == min(absent, threshold[1 - i][0] + free)
        assert binary == fits
        if fits:
            yes += 1
        else:
            no += 1
    print(f"Two-fact tree systems: {yes} have a shared response, {no} do not.")


def forks(n):
    # Scale all prices by 4n, including the epsilon discount of one scaled unit.
    scale = 4 * n

    def side(indices):
        # A plan records the union of purchased sources and the rest of the cost.
        if len(indices) == 1:
            i = indices[0]
            p = 5 * scale // 2
            plans = [(0, p), (1 << (2 * i), scale), (1 << (2 * i + 1), scale)]
        else:
            mid = len(indices) // 2
            c, left = side(indices[:mid])
            d, right = side(indices[mid:])
            p = c + d + scale - 1
            plans = [(0, p)] + [
                (a | b, r + s + scale) for (a, r), (b, s) in product(left, right)
            ]
        assert min(r + source_cost[a] for a, r in plans[1:]) > p
        return p, plans

    checked = 0
    for choice in range(1 << n):
        prices = [
            (2 if ((choice >> i) & 1) == x else 4) * scale
            for i in range(n)
            for x in range(2)
        ]
        preferred = sum(1 << i for i, p in enumerate(prices) if p == 2 * scale)
        source_cost = [
            sum(p for i, p in enumerate(prices) if j & (1 << i))
            for j in range(1 << (2 * n))
        ]
        _, plans = side(range(n))
        h = (6 * n - 1) * scale
        winners = []
        for (a, r), (b, s) in product(plans, plans):
            cost = r + s + scale + source_cost[a | b]
            if cost <= h:
                winners.append((cost, a, b))
            checked += 1
        assert winners == [(h, preferred, preferred)]
    print(
        f"Forks n={n}: {1 << n} distinct active inequalities, {checked} plans checked."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    shared(2, "Two facts, prices 1 or 2", *two_facts())
    shared(3, "Three facts, unit prices", *presentations(3, [1] * 19))
    mixed = [3, 3, 3, 1, 1, 1, 3, 3, 3, 2, 3, 2, 2, 1, 1, 3, 3, 3, 1]
    shared(3, "Three facts, fixed mixed prices", *presentations(3, mixed))
    hidden()
    slopes()
    for groups in range(2, 6):
        forks(groups)
