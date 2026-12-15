#!/usr/bin/env python3
"""Exact small checks for the rank bound with alternating spacers over F_2.

The chronological positions are x,s,x,s,...,x.  All orders of these
positions and all possible diagonals are checked for n <= 4.
Run with Python 3.10 or later and assertions enabled.
"""

from itertools import permutations

if not __debug__:
    raise SystemExit("Assertions are required.")


def rank(cols):
    rows = {}
    for v in cols:
        while v:
            i = v.bit_length()
            if i not in rows:
                rows[i] = v
                break
            v ^= rows[i]
    return len(rows)


def components(size, edges):
    labels = list(range(size))
    for a, b in edges:
        x, y = labels[a], labels[b]
        if x != y:
            labels = [x if z == y else z for z in labels]
    return len(set(labels))


def check(n):
    m = 2*n-1
    tests = equal = total = 0
    for order in permutations(range(m)):
        f = tuple(order.index(i) for i in range(m))
        # Inversion matrix computed from comparisons of the two orders.
        inv = tuple(sum(1 << j for j in range(m)
                        if (j < i) != (f[j] < f[i])) for i in range(m))
        pref = [0]
        for x in order:
            pref.append(pref[-1] ^ (1 << x))
        for ds in range(1 << (n-1)):
            fixed = [inv[2*i+1] ^ (((ds >> i) & 1) << (2*i+1))
                     for i in range(n-1)]
            d = rank(fixed)
            # Each spacer matches the two gaps beside it. The outer gaps
            # stay fixed. The owner of a slot always belongs to {0,...,n-1}.
            a = [0] * (2*n)
            a[-1] = m
            for i in range(n-1):
                u = f[2*i+1]
                bit = (ds >> i) & 1
                a[2*i+1], a[2*i+2] = u+bit, u+1-bit
            owners = [[] for _ in range(2*n)]
            ext = [0] + fixed + [0]
            for i in range(n):
                z = f[2*i]
                slots = (a[2*i], a[2*i+1], z, z+1)
                for j in slots:
                    owners[j].append(i)
                x, y, p, q = (pref[j] for j in slots)
                assert x ^ y ^ p ^ q == ext[i] ^ ext[i+1]
                assert x ^ p == ext[i] ^ inv[2*i]
                assert y ^ q == ext[i+1] ^ inv[2*i]
            assert all(len(v) == 2 for v in owners)
            assert d == n - components(n, owners)
            forbidden = [(a[2*i], a[2*i+1]) for i in range(n)]
            forbidden += [(f[2*i], f[2*i]+1) for i in range(n)]
            assert components(2*n, forbidden) <= n
            best = m + 1
            for dx in range(1 << n):
                chosen = [inv[2*i] ^ (((dx >> i) & 1) << (2*i))
                          for i in range(n)]
                score = rank(fixed + chosen)
                routes = [(a[2*i+b], f[2*i]+(b ^ ((dx >> i) & 1)))
                          for i in range(n) for b in range(2)]
                assert score == 2*n - components(2*n, routes)
                best = min(best, score)
                total += 1
            assert best <= 2*d, (f, ds, best, d)
            equal += best == 2*d
            tests += 1
    print(f"n={n}: {tests} orders with spacer diagonals, {total} full diagonals, "
          f"{equal} attained equality.")


if __name__ == "__main__":
    for size in range(1, 5):
        check(size)
    print("All spacer rank and circuit checks passed.")
