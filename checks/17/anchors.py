#!/usr/bin/env python3
"""Exhaust the incidence and multiplicity rules for small charge tables.

Each input word y has one marked pair. The free data at each mismatch
have q choices, one zero. This is a test of the combinatorial decomposition
after the geometric price and multiplicity rules have been established.
Run with Python 3.10+ and assertions enabled. No external packages.
"""
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def submasks(x):
    d = x
    while True:
        yield d
        if not d:
            return
        d = (d-1) & x


def check(n, values, q):
    order = 1 << n
    words = range(order)
    subsets = [tuple(submasks(d)) for d in words]
    cost = [2*d.bit_count() for d in words]
    choices = [(q-1)**d.bit_count() for d in words]
    # Bit j of down[mask] means that question set j is nonempty and
    # contained in mask. Thus a single integer compares all intersections.
    down = [sum(1 << j for j in submasks(mask) if j)
            for mask in range(1 << order)]
    tables = patterns = 0
    for charge in product(values, repeat=order):
        tables += 1
        prices, marked = [], []
        occurrences = {}
        for b in words:
            fees = [charge[y]+cost[b ^ y] for y in words]
            best = min(fees)
            prices.append(best)
            marked.append([y for y in words if fees[y] == best])
            for y in marked[-1]:
                for d in subsets[b ^ y]:
                    # d records precisely the nonzero positions.
                    key = y,d
                    occurrences[key] = occurrences.get(key,0) | (1 << b)
        above = [sum(1 << b for b in words if prices[b] == prices[x]+cost[x ^ b])
                 for x in words]
        common, forced = 0, 0
        classes = [0]*order
        for (y,d),mask in occurrences.items():
            x = y ^ d
            assert mask == above[x]
            classes[x] += choices[d]
            common |= down[mask]
        for x in words:
            assert classes[x] == sum(choices[x ^ y] for y in marked[x]) > 0
            forced |= down[above[x]]
            total = sum(classes[u] for u in words if above[u] >> x & 1)
            assert total == sum(q**(x ^ y).bit_count() for y in marked[x])
        assert common == forced
        patterns += len(occurrences)
    assert tables == len(values)**order
    print(f"{n} bits, {tables} charge tables, {patterns} feasible marked-pair and support combinations,",
          f"{tables*((1 << order)-1)} intersection tests")


if __name__ == "__main__":
    check(1, range(7), 2)
    check(2, range(7), 3)
    check(3, (0,1,2,5), 277993965)
