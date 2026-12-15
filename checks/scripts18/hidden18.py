"""Finite checks of deadlines and private memory. Requires only Python 3.10+."""
from itertools import combinations
from math import inf


def subsets(names, empty=True):
    for k in range(int(not empty), len(names) + 1):
        for group in combinations(sorted(names), k):
            yield frozenset(group)


def transcripts(left, start=True):
    for gifts in subsets(left, start):
        rest = left - gifts
        for demand in subsets(rest, False):
            first = ((gifts, demand),)
            yield first
            for tail in transcripts(rest - demand, False):
                yield first + tail


def price(rules, word):
    # Every edge increases the set of facts. Breadth by cardinality is topological.
    states = {frozenset(): 0}
    outputs = frozenset(b for _, b in rules)
    for gift, demand in word:
        if not demand <= outputs:
            return inf  # all queries below have disjoint gifts and demands
        before, states = states, {}
        for known, cost in before.items():
            new = known | gift
            states[new] = min(cost, states.get(new, inf))
        frontier = list(states)
        for facts in frontier:
            cost = states[facts] + 1
            for needed, done in rules:
                if done not in facts and needed <= facts:
                    new = facts | {done}
                    if cost < states.get(new, inf):
                        states[new] = cost
                        frontier.append(new)
        states = {s: c for s, c in states.items() if demand <= s}
        if not states:
            return inf
    return min(states.values())


def chain(n, j=0):
    def t(i):
        return ('t', j, i)
    rules = [(set(), t(1))]
    for i in range(2, n + 1):
        rules.append(({t(i - 1), f'a{i}'}, t(i)))
    for i in range(1, n + 1):
        need = {t(i)} | ({f'a{i+1}'} if i == j else set())
        rules.append((need, f'b{i}'))
    return rules


def rounds(k):
    r = chain(k)
    s = chain(k-1) + sum((chain(k, j) for j in range(1, k)), [])
    facts = {f'a{i}' for i in range(2,k+1)} | {f'b{i}' for i in range(1,k+1)}
    total = diffs = 0
    for w in transcripts(facts):
        total += 1
        p, q = price(r, w), price(s, w)
        if p != q:
            assert len(w) == k and p == 2*k and q == p + 1
            diffs += 1
    assert diffs == 1
    print(f'k={k}, {total} transcripts, {diffs} discrepancy at {k} deadlines')


def memory(m):
    names = list(range(m))
    b = lambda i: f'b{i}'
    c = lambda i: f'c{i}'
    t = lambda i: f't{i}'
    rules = []
    for i in names:
        rules.extend([(set(), t(i)), ({t(i)}, b(i)), ({t(i), 'z'}, c(i))])
    x = set(map(b, names))
    for a in ['z'] + list(map(c, names)):
        assert price(rules, [(x, {a})]) == inf
    matrix = {}
    for S in subsets(names):
        for T in subsets(names):
            w = [(x - set(map(b, S)), set(map(b, S))), ({'z'}, set(map(c, T)))]
            matrix[S,T] = price(rules, w)
            assert matrix[S,T] == len(S) + len(T) + len(S | T)
    for S,T in matrix:
        assert matrix[S,T] + matrix[T,S] - matrix[S,S] - matrix[T,T] == len(S ^ T)
    print(f'm={m}, {len(matrix)} entries, all crossed gaps verified')


if __name__ == '__main__':
    for k in (2,3):
        rounds(k)
    for m in range(1,5):
        memory(m)
