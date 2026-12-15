#!/usr/bin/env python3
"""Check binary order ranks and the alternating-cycle reduction.

Use Python 3.10+ with assertions enabled. The breakpoint oracle omits common
edges, then maximizes the number of balanced edge groups by exact cover.
Each balanced group decomposes into alternating closed trails. Conversely
each alternating closed trail is balanced, so this gives the same optimum.
"""

from functools import cache
from itertools import permutations

if not __debug__:
    raise SystemExit("Assertions are required.")


def alternating(p):
    n = len(p)
    source = {(i, i+1) for i in range(-1, n)}
    order = (-1,) + p + (n,)
    target = {tuple(sorted(pair)) for pair in zip(order, order[1:])}
    red = sorted(source-target)
    blue = sorted(target-source)
    m = len(red)
    assert m == len(blue)

    def profiles(edges):
        # Radix four is enough, since each degree is at most two.
        values = [0]
        for i, j in edges:
            sig = 4**(i+1) + 4**(j+1)
            values += [v+sig for v in values]
        return values

    possible = {}
    for mask, degree in enumerate(profiles(blue)):
        possible.setdefault(degree, []).append(mask)
    groups = [[] for _ in range(m)]
    for mask, degree in enumerate(profiles(red)):
        if mask:
            for partner in possible.get(degree, []):
                groups[mask.bit_length()-1].append((mask, partner))

    @cache
    def solve(x, y):
        if x == 0:
            assert y == 0
            return 0
        choices = groups[x.bit_length()-1]
        return 1 + max(solve(x ^ r, y ^ b) for r, b in choices
                       if r & x == r and b & y == b)

    return m - solve((1 << m)-1, (1 << m)-1)


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def cycles(pos, d):
    # Endpoints of first-order gaps, labeled by second-order gap indices.
    n = len(pos)
    slots = [0]
    for i, q in enumerate(pos):
        flip = d >> i & 1
        slots.extend((q+flip, q+1-flip))
    slots.append(n)
    adj = [[] for _ in range(n+1)]
    for a, b in zip(slots[::2], slots[1::2]):
        adj[a].append(b)
        adj[b].append(a)
    assert all(len(row) == 2 for row in adj)
    unused = set(range(n+1))
    c = 0
    while unused:
        todo = [unused.pop()]
        c += 1
        while todo:
            x = todo.pop()
            for y in adj[x]:
                if y in unused:
                    unused.remove(y)
                    todo.append(y)
    return c


def check(p):
    n = len(p)
    pos = tuple(map(p.index, range(n)))
    breaks = sum(abs(x-y) != 1 for x, y in zip(pos, pos[1:]))
    rows = [sum(1 << j for j in range(n) if (i-j)*(pos[i]-pos[j]) < 0)
            for i in range(n)]
    best = n
    for d in range(1 << n):
        s = rank(row | ((1 << i) & d) for i, row in enumerate(rows))
        assert s == n+1-cycles(pos, d)
        assert breaks <= 2*s
        best = min(best, s)
    assert best == alternating(p)
    return best > 0 and breaks == 2*best


if __name__ == "__main__":
    for n in range(1, 7):
        trials = sharp = 0
        for order in permutations(range(n)):
            sharp += check(order)
            trials += 1
        print(f"n={n}: {trials << n} diagonal tests, {trials} exact covers, {sharp} positive equalities.")
    print("All gap counts, break inequalities and alternating optima agree.")
