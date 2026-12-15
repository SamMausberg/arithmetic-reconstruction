"""Unit-rule test of the private tree comparison with identical static costs.

Run with python3 trees18.py and assertions enabled. No external packages.
"""
from itertools import product
from math import inf
from random import Random

def rules_for(n, clauses=None):
    # Inputs 2*i and 2*i+1 are the two signs of variable i.
    # A clause is represented by the partial assignment falsifying it.
    # The value -1 designates a variable absent from that clause.
    rules = []
    def add(head, *premises):
        assert len(premises) <= 2
        rules.append((head, premises))
    next_label = 2 * n
    all_signs = (-1,) * n
    copies = [(all_signs, False)] if clauses is None else (
        [(c, False) for c in clauses] + [(all_signs, True)])
    for c, extra in copies:
        leaves = []
        for i, value in enumerate(c):
            for sign in (0, 1):
                if value in (sign, -1):
                    add(next_label, 2 * i + sign)
            leaves.append(next_label)
            next_label += 1
        root = leaves[0]
        for leaf in leaves[1:]:
            add(next_label, root, leaf)
            root = next_label
            next_label += 1
        if extra:
            add(-1, root, 0)
            add(-1, root, 1)
        else:
            add(-1, root)
    rules = [(next_label if h == -1 else h, p) for h, p in rules]
    assert all(all(i < h for i in p) for h, p in rules)
    return sorted(rules)

def price(rules, p):
    # One topological sweep evaluates these acyclic rules. The last
    # element is h, initially unavailable unless a purchase is added.
    h = rules[-1][0]
    best = list(p) + [inf] * (h + 1 - len(p))
    for y, premises in rules:
        value = best[premises[0]] + 1
        if len(premises) == 2:
            value += best[premises[1]]
        best[y] = min(best[y], value)
    return best[h]

def run(n, formulas, vectors):
    all_inputs = list(product((0, 1), repeat=n))
    a = rules_for(n)
    prices = {p: price(a, p) for p in vectors}
    counts = dict(formulas=0, satisfiable=0, static=0, finite=0)
    for clauses in formulas:
        counts["formulas"] += 1
        b = rules_for(n, clauses)
        failures = [x for x in all_inputs if any(
            all(v == -1 or v == u for v, u in zip(c, x)) for c in clauses)]
        satisfiable = len(failures) != 2**n
        counts["satisfiable"] += int(satisfiable)
        witnessed = False
        for p, left in prices.items():
            right = price(b, p)
            if inf in p or not any(p):
                assert left == right
                counts["static"] += 1
            else:
                def term(x):
                    return sum(p[2*i + v] for i, v in enumerate(x))
                full = min(map(term, all_inputs))
                partial = min(map(term, failures))
                assert left == 2*n + full
                assert right == 2*n + min(partial, full + min(p[:2]))
                assert right >= left
                witnessed |= right != left
                counts["finite"] += 1
        assert witnessed == satisfiable
    print(n, "variables", counts)

def clauses(n):
    return [c for c in product((-1, 0, 1), repeat=n) if any(v != -1 for v in c)]

def vectors(n):
    return sorted(set(product((0, inf), repeat=2*n)) |
                  set(product((1, 2), repeat=2*n)))

c = clauses(2)
run(2, ([cl for i, cl in enumerate(c) if mask >> i & 1]
        for mask in range(1, 1 << len(c))), vectors(2))
r = Random(1831)
c = clauses(3)
run(3, (r.sample(c, r.randrange(1, len(c)+1)) for _ in range(128)), vectors(3))
