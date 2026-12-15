#!/usr/bin/env python3
"""Check coset products and simultaneous word compression.

Python 3.10+, assertions enabled. Run with orders16.py in this directory.
Here p is the label length, so the criticality index would be p+1.
"""

from itertools import combinations, product
from random import Random
from orders16 import add, basis, dot

if not __debug__:
    raise SystemExit("Assertions are required.")


def all_spaces(d):
    spaces = {()}
    for x in range(1, 1 << d):
        spaces.update({add(V, x) for V in spaces})
    return spaces


def keep(word, l):
    if not word:
        return ()
    W = [()] * l
    out = [word[0]]
    for a, b in zip(word, word[1:]):
        for j, V in enumerate(W):
            X = add(V, a ^ b)
            if X != V:
                out.append(b)
                W[j] = X
                break
    return tuple(out)


def runs(word, V):
    ans = []
    for x in word:
        for y in V:
            x = min(x, x ^ y)
        if not ans or x != ans[-1]:
            ans.append(x)
    return ans


def check_words(rng):
    for d in range(1, 6):
        spaces = all_spaces(d)
        tests = 0
        for _ in range(80):
            word = tuple(rng.choices(range(1 << d), k=rng.randrange(10, 100)))
            l = rng.randrange(1, 9)
            short = keep(word, l)
            assert len(short) <= 1+l*d
            for A in spaces:
                original = runs(word, A)
                sample = runs(short, A)
                assert sample[:l+1] == original[:l+1]
                tests += 1
        print(f"d={d}: {tests} quotient run comparisons, all {len(spaces)} subspaces.")


def target(word, labels, p):
    """Tournament of word with extra vertex. Detect transitivity by scores."""
    n = len(word)
    points = [0] * (n+1)
    for i, j in combinations(range(n+1), 2):
        backward = (word[i] >> p if j == n else dot(word[i] % (1 << p), word[j]))
        change = backward ^ dot(labels[i], labels[j])
        points[j if change else i] += 1
    if len(set(points)) == n+1:
        return sorted(range(n+1), key=lambda j: -points[j])


def check_cosets(rng):
    cases = generated = nontrivial = 0
    for p in range(3):
        words = (product(range(2 << p), repeat=4) if p < 2 else
                 (tuple(rng.choices(range(8), k=4)) for _ in range(32)))
        for word in words:
            n = len(word)
            for labels in product(range(1 << p), repeat=n+1):
                order = target(word, labels, p)
                if order is None:
                    continue
                cases += 1
                cols = [(w % (1 << p)) | (z << p) for w, z in zip(word, labels)]
                H = [sum(dot(x, y) << i for i, x in enumerate(cols)) for y in cols]
                pos = list(map(order.index, range(n)))
                first = [0] + [i for i in range(1, n) if H[i] != H[i-1]
                               or abs(pos[i]-pos[i-1]) != 1]
                assert len(first) <= 2*len(basis(H))+2 <= 4*p+2
                span = {0}
                for x in cols:
                    span |= {x ^ y for y in span}
                R = {x for x in span if all(dot(x, y) == 0 for y in cols)}
                # Each entry stores an actual preimage for the projected coset.
                cosets = []
                for j, i in enumerate(first):
                    pairs = {}
                    for x in R:
                        correction = (x % (1 << p)) | (dot(x >> p, labels[-1]) << p)
                        pairs[word[i] ^ correction] = labels[i] ^ (x >> p)
                    stop = first[j+1] if j+1 < len(first) else n
                    assert all(word[t] in pairs for t in range(i, stop))
                    cosets.append(tuple(pairs.items()))
                nontrivial += len(cosets[0]) > 1
                for _ in range(3):
                    chosen = []
                    for pairs in cosets:
                        chosen.extend(rng.choices(pairs, k=rng.randrange(4)))
                    changed = tuple(a for a, b in chosen)
                    new_labels = tuple(b for a, b in chosen) + (labels[-1],)
                    assert target(changed, new_labels, p) is not None
                    generated += 1
    print(f"{cases} successful scans, {nontrivial} nontrivial directions, {generated} coset products checked.")


if __name__ == "__main__":
    rng = Random(160517)
    check_words(rng)
    check_cosets(rng)
