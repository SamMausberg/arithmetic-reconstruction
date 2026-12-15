"""Check the six repair budgets on small extremal triples.

Run with Python 3, using only the standard library. The search constructs
the group from the presentation, generates its subgroups and tests repairs
by sums and intersections. It does not use the character obstruction.

For d > 0 the maximal failing budgets have all r_i = u_i + a and all
s_i = v_i + d - 1 - a for 0 <= a < d. The minimal passing budgets
concentrate a units of excess removal and d - a of excess addition on
one label each, including a = 0,d. An unused direction gets zero budget.
Both feasibility and the claimed criterion are increasing in every budget,
so these finite boundary checks decide the comparison for all six-tuples.
"""

from functools import lru_cache
from itertools import product


LABELS = range(3)
# Prime, defect, upper bound on the sum of the six outer lengths.
RANGES = ((2, 1, 4), (2, 2, 3), (2, 3, 1), (3, 1, 3), (3, 2, 1))


def boundary(u, v, d):
    """Yield removals, additions and the predicted feasibility."""
    for a in range(d):
        yield tuple(t + a for t in u), tuple(t + d - 1 - a for t in v), False
    for a in range(d + 1):
        for i in LABELS if a else (None,):
            for j in LABELS if d - a else (None,):
                r = tuple(u[k] + a if k == i else 0 for k in LABELS)
                s = tuple(v[k] + d - a if k == j else 0 for k in LABELS)
                yield r, s, True


def presentation(p, u, v, d):
    """Return the addition table and the images of z_0,z_1,z_2,x_0,x_1,x_2."""
    widths = tuple(p**t for t in v + (u[0] + d, u[1] + d, u[2]))

    def reduce_word(word):
        z = list(word)
        # Eliminate p^u_2 x_2 using the last relation first. Multiplying
        # it by p^d recovers the omitted relation for p^(u_2+d) x_2.
        carry, z[5] = divmod(z[5], widths[5])
        for i in (0, 1):
            z[i + 3] -= carry * p**u[i]
        for i in (0, 1):
            carry, z[i + 3] = divmod(z[i + 3], widths[i + 3])
            z[(i + 1) % 3] += carry
            z[(i - 1) % 3] -= carry
        for i in LABELS:
            z[i] %= widths[i]
        return tuple(z)

    words = list(product(*(range(width) for width in widths)))
    index = {word: j for j, word in enumerate(words)}
    units = [index[reduce_word(int(i == j) for i in range(6))] for j in range(6)]
    table = [[index[reduce_word(a + b for a, b in zip(x, y))] for y in words]
             for x in words]
    return table, units


def extend(table, subgroup, generator):
    """Adjoin one element by adding all its cosets."""
    result = set(subgroup)
    x = generator
    while x not in result:
        result.update(table[x][h] for h in subgroup)
        x = table[x][generator]
    return frozenset(result)


def subgroups(table):
    """Every subgroup has a chain of one-generator extensions from zero."""
    seen = {frozenset({0})}
    pending = list(seen)
    while pending:
        h = pending.pop()
        remaining = set(range(len(table))) - h
        while remaining:
            x = min(remaining)
            # Skip the rest of this coset only. Other cosets in <h,x>
            # can generate smaller extensions when x has high order.
            remaining.difference_update(table[x][t] for t in h)
            g = extend(table, h, x)
            if g not in seen:
                seen.add(g)
                pending.append(g)
    return sorted(seen, key=lambda h: (len(h), sorted(h)))


def check(p, u, v, d):
    table, units = presentation(p, u, v, d)
    lattice = subgroups(table)
    lengths = {p**t: t for t in range(sum(u) + sum(v) + 2*d + 1)}

    def length(h):
        return lengths[len(h)]

    @lru_cache(maxsize=None)
    def join(h, g):
        return frozenset(table[x][y] for x in h for y in g)

    def law(h, g, k):
        return h & join(g, k) == join(h & g, h & k)

    original = []
    for i in LABELS:
        h = frozenset({0})
        for j in (3 + i, (i + 1) % 3, (i - 1) % 3):
            h = extend(table, h, units[j])
        original.append(h)
    common = original[0] & original[1] & original[2]
    costs = []
    for i in LABELS:
        h, g, k = original[i], original[i - 1], original[i - 2]
        middle = h & join(g, k)
        actual = (length(h) - length(middle), length(g & k) - length(common),
                  length(middle) - length(join(h & g, h & k)))
        if actual != (u[i], v[i], d):
            raise AssertionError(("invariants", p, u, v, d, i, actual))
        costs.append([(length(h) - length(h & y), length(y) - length(h & y), y)
                      for y in lattice])

    def feasible(r, s):
        choices = [[y for lost, gained, y in row if lost <= r[i] and gained <= s[i]]
                   for i, row in enumerate(costs)]
        for h, g, k in product(*choices):
            if law(h, g, k) and law(g, k, h) and law(k, h, g):
                return True
        return False

    counts = [0, 0]
    for r, s, expected in boundary(u, v, d):
        if feasible(r, s) != expected:
            raise AssertionError(("budgets", p, u, v, d, r, s, expected))
        counts[expected] += 1
    join.cache_clear()
    return counts


def main():
    total = [0, 0, 0]
    print("p d outer_bound presentations infeasible feasible")
    for p, d, bound in RANGES:
        batch = [0, 0, 0]
        for outer in product(range(bound + 1), repeat=6):
            if sum(outer) <= bound:
                no, yes = check(p, outer[:3], outer[3:], d)
                batch[0] += 1
                batch[1] += no
                batch[2] += yes
        print(p, d, bound, *batch)
        total = [a + b for a, b in zip(total, batch)]
    print("Verified", total[0], "presentations and", sum(total[1:]), "boundary budgets")


if __name__ == "__main__":
    main()
