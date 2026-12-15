#!/usr/bin/env python3
"""Check compressed scans for inversion number, including multiplicities.

Run alongside orders16.py with Python 3.10+ and assertions enabled.
The output counts ordered lists of subsets, allowing empty subsets.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb
from random import Random

from orders16 import (add, apply, basis, direct_count, direct_minimum,
                      dot, identity, patterns, symmetric, tournament)

if not __debug__:
    raise SystemExit("Assertions are required.")


def kind(M):
    """Rank and whether the form is alternating."""
    return len(basis(M)), not any(x >> i & 1 for i, x in enumerate(M))


def restriction(M, W):
    images = [apply(M, x) for x in W]
    return tuple(sum(dot(y, z) << j for j, y in enumerate(W)) for z in images)


def factors(H):
    """Decompose into rank-one terms, adding a slot for nonzero alternating H."""
    n = len(H)
    M = list(H)
    forms = []
    while any(M):
        for i, x in enumerate(M):
            if x >> i & 1:
                forms.append(x)
                M = [y ^ (x if x >> j & 1 else 0) for j, y in enumerate(M)]
                break
        else:
            # Split off a hyperbolic plane and absorb it in one square.
            x = next(v for v in M if v)
            y = M[x.bit_length()-1]
            M = [z ^ (x if y >> j & 1 else 0) ^ (y if x >> j & 1 else 0)
                 for j, z in enumerate(M)]
            u = forms.pop() if forms else 0
            forms += [u ^ x, u ^ y, u ^ x ^ y]
    r, alt = kind(H)
    assert len(forms) == r + int(alt and r > 0)
    labels = tuple(sum((x >> j & 1) << i for i, x in enumerate(forms)) for j in range(n))
    assert restriction(identity(len(forms)), labels) == H
    return labels


def gaussian(n, s):
    a = b = 1
    for i in range(s):
        a *= (1 << (n-i))-1
        b *= (1 << (s-i))-1
    return a // b


@cache
def embed(d, alt, r, hyper, s):
    """Injective isometries of rank r with radical dimension s.

    The ambient form is nonsingular of dimension d, alternating iff alt.
    The domain has a nonsingular alternating part iff hyper.
    """
    if r+s > d:
        return 0
    if r+s == 0:
        return 1
    M = tuple(1 << (i ^ 1) for i in range(d)) if alt else identity(d)
    total = 0
    for x in range(1, 1 << d):
        l = apply(M, x)
        unit = r and not hyper
        if dot(l, x) != int(bool(unit)):
            continue
        if unit:
            W = basis(v for v in range(1 << d) if not dot(v, l))
            e, a = kind(restriction(M, W))
            assert e == d-1
            total += embed(e, a, r-1, hyper, s)
        elif r:
            for y in range(1 << d):
                h = apply(M, y)
                if not dot(y, l) or dot(y, h):
                    continue
                W = basis(v for v in range(1 << d) if not dot(v, l) and not dot(v, h))
                e, a = kind(restriction(M, W))
                assert e == d-2
                total += embed(e, a, r-2, hyper, s)
        else:
            # On the perpendicular hyperplane the form descends to
            # the quotient. Each projected vector has two lifts.
            W = basis(v for v in range(1 << d) if not dot(v, l))
            e, a = kind(restriction(M, W))
            assert e == d-2
            total += (1 << (s-1)) * embed(e, a, 0, hyper, s-1)
    return total


@cache
def multiplicity(n, k, r, alt):
    # Kernel is an arbitrary subspace of the radical, of codimension s in it.
    return sum(gaussian(n-r, s) * embed(k, not k, r, alt, s)
               for s in range(min(n-r, k-r)+1))


def check_multiplicity():
    tested = 0
    for n in range(1, 5):
        matrices = list(symmetric(n))
        for k in range(5):
            count = Counter(restriction(identity(k), labels)
                            for labels in product(range(1 << k), repeat=n))
            for H in matrices:
                factors(H)
                actual = multiplicity(n, k, *kind(H))
                assert actual == count[H], (n, k, H, actual, count[H])
                tested += 1
    print(f"{tested} prescribed Gram counts checked against all labels.")


def scan(word, B, k):
    """Counts via compressed tagged spans, maximal intervals and Gram types."""
    n = len(word)
    total = 0
    feasible_rank = False
    for perm, rev, sizes, delta in patterns(n, k):
        l = len(perm)
        F = B + tuple(row << len(B) for row in delta)
        cap = k + len(F)
        states = Counter({(-1, 0, 0, ()): 1})
        for i, u in enumerate(word):
            nxt = Counter()
            for (a, length, h, V), count in states.items():
                options = []
                if a >= 0 and sizes[a] == 2:
                    options.append((a, 2))
                if a+1 < l and (a == -1 or length == sizes[a]):
                    options.append((a+1, 1))
                for j, size in options:
                    if n-i-1 < sizes[j]-size + sum(sizes[j+1:]):
                        continue
                    x = u | (1 << (len(B)+j))
                    nxt[j, size, h, add(V, x)] += count
                    if h < cap:
                        y = x | (1 << (len(F)+h))
                        nxt[j, size, h+1, add(V, y)] += count
            states = nxt
        for (a, length, h, V), count in states.items():
            if a != l-1 or length != sizes[a]:
                continue
            extended = F + tuple(1 << (len(F)+j) for j in range(h))
            r, alt = kind(restriction(extended, V))
            feasible_rank |= r <= k
            total += count * multiplicity(n, k, r, alt)
    return total, feasible_rank


def compressions(word, dim, tags):
    """Generate a superset of attainable spans, forgetting run lengths."""
    l = len(tags)
    for joins in product((0, 1), repeat=l-1):
        W = ()
        runs = [tags[0]]
        for i, j in enumerate(joins):
            if j:
                W = add(W, (tags[i] ^ tags[i+1]) << dim)
            else:
                runs.append(tags[i+1])
        todo = [(0, 0, W, 0)]
        while todo:
            i, a, V, depth = todo.pop()
            assert depth <= dim + l + len(runs) - 1
            while i < len(word):
                X = add(V, word[i] | (runs[a] << dim))
                if X == V:
                    i += 1
                    continue
                if a+1 < len(runs):
                    todo.append((i, a+1, V, depth+1))
                todo.append((i+1, a, X, depth+1))
                break
            else:
                yield V


def check_compression(rng):
    total = 0
    for _ in range(120):
        d = rng.randrange(1, 5)
        word = rng.choices(range(1 << d), k=rng.randrange(6, 15))
        l = rng.randrange(1, 6)
        tags = rng.choices(range(1 << l), k=l)
        superset = set(compressions(word, d, tags))
        for cuts in combinations(range(1, len(word)), l-1):
            ends = (0,) + cuts + (len(word),)
            V = basis(word[i] | (tags[j] << d)
                      for j in range(l) for i in range(ends[j], ends[j+1]))
            assert V in superset
            total += 1
    print(f"{total} run partitions checked against compressed span enumeration.")


def check_tournaments(rng):
    for n in range(1, 6):
        limit = 1 << comb(n, 2)
        inputs = range(limit) if n <= 4 else sorted({0, *rng.sample(range(limit), 5)})
        tested = 0
        for b in inputs:
            T = tournament(n, b)
            best = direct_minimum(T)
            for k in range(3):
                # Use a separate exhaustive search for the old prefix.
                old = range(n-1)
                for v in product(range(1 << k), repeat=n-1):
                    wins = [sum(T[i][j] ^ dot(v[i], v[j]) for j in old if i != j) for i in old]
                    if len(set(wins)) == n-1:
                        order = sorted(old, key=lambda i: -wins[i])
                        B = identity(k) + (1 << (k+1), 1 << k)
                        word = tuple(v[i] | (T[-1][i] << k) for i in order) + (1 << (k+1),)
                        got, has_rank = scan(word, B, k)
                        break
                else:
                    # If the old budget only admits a rank certificate, the
                    # Gram oracle would need a different old form.
                    assert best > k
                    got, has_rank = 0, False
                assert has_rank == (best <= k)
                actual = direct_count(T, k)
                assert actual == got, (n, k, b, actual, got)
                tested += 1
        print(f"n={n}: {tested} tagged span counts and rank tests agree with direct enumeration.")


if __name__ == "__main__":
    rng = Random(34016)
    check_multiplicity()
    check_compression(rng)
    check_tournaments(rng)
