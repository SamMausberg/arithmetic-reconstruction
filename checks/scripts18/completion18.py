"""Check the completion theorem on the entire three-fact {0,1,infinity} domain.

Standard library only. Run python3 completion18.py with assertions enabled.
"""
from functools import cache
from itertools import permutations, product
from math import inf

# A word lists the prerequisite gift mask for each output in {1,2,4}.
# An absent output has no row. The empty word is indexed by zero.
letters = (1, 2, 4)
words = [()]
for gifts, demands in product(range(8), range(1, 8)):
    if not (gifts & demands):
        words.append(tuple((x, gifts) for x in letters if demands & x))
for x, y, z in permutations(letters):
    words.append(((x, 0), (z, y)))
assert len(set(words)) == 26


def closure_on_facts(rows, given):
    while True:
        start = given
        for fact, pre in rows:
            if (pre & given) == pre:
                given |= fact
        if given == start:
            return start


def served(pair):
    # Compute what this pair of scripts can supply from each possible
    # set of gifts. Persistence permits separate saturation per deadline.
    reach = [closure_on_facts(pair, g) for g in range(8)]
    return sum(1 << t for t, w in enumerate(words)
               if all(reach[g] & x for x, g in w))


edges = [[served(u + v) for v in words] for u in words]


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def add(closed, j):
    missing = 1 << j
    while missing:
        current = missing & -missing
        closed |= current
        for other in indices(closed):
            missing |= edges[current.bit_length() - 1][other]
        missing &= ~closed
    return closed


# In the three-valued case, the binary inequality is equivalent to
# closure of each of F = {finite entries} and Z = {zero entries}.
closed_sets = {1}
for j in range(1, len(words)):
    closed_sets |= {add(s, j) for s in closed_sets}
for s in closed_sets:
    assert all(edges[i][j] & ~s == 0 for i in indices(s) for j in indices(s))
print("Closed sets on 26 words including the empty word", len(closed_sets))


def check_table(finite, zero):
    # Prices scaled by 10, so epsilon becomes 1. A token may be acquired
    # immediately before its first output, because nothing else consumes
    # it. Explore every useful visible production in arbitrary order.
    price = [0 if zero >> t & 1 else 10 if finite >> t & 1 else inf
             for t in range(len(words))]
    rules = [(x, g, 1 << j, price[j] + 1)
             for j in indices(finite) for x, g in words[j]]

    @cache
    def run(known, tokens, remaining):
        while remaining:
            x, g = remaining[0]
            known |= g
            if not (known & x):
                break
            remaining = remaining[1:]
        if not remaining:
            return 0
        best = inf
        for x, pre, token, opening in rules:
            if not (known & x) and (known & pre) == pre:
                cost = 1 + (0 if tokens & token else opening)
                best = min(best, cost + run(known | x, tokens | token, remaining))
        return best

    # Gift sets within one word are nested in the order of our rows.
    # A later gift is admitted as soon as its preceding demands hold.
    errors = []
    for j, w in enumerate(words):
        v = run(0, 0, w)
        if j == 0:
            assert v == 0
        elif price[j] == inf:
            assert v == inf
        else:
            assert 0 < v - price[j] <= 4
            errors.append(v - price[j])
    run.cache_clear()
    return len(errors), max(errors, default=0)


count = checked = worst = 0
for finite in closed_sets:
    for zero in closed_sets:
        if not zero & ~finite:
            n, gap = check_table(finite, zero)
            count += 1
            checked += n
            worst = max(worst, gap)
print("Tables with entries in {0, 1, infinity}", count)
print("Entries checked", count * len(words))
print("Finite nonempty entries checked", checked)
print("Largest excess divided by epsilon", worst)
