#!/usr/bin/env python3
"""Checks for the block and word arguments in Inverting a tournament.

Python 3.10+, standard library. Rows and vectors are binary integer masks.
The explicit-label span scan checks the tagged array method independently.
The small-case oracles do not use the algorithm's signed intervals, scan
state or compression. Witnesses are kept explicitly instead of by pointers.
"""

from functools import cache
from itertools import combinations, permutations, product
from math import comb
from random import Random

if not __debug__:
    raise SystemExit("Assertions are required.")


def dot(x, y):
    return (x & y).bit_count() % 2


def apply(form, x):
    return sum(dot(row, x) << i for i, row in enumerate(form))


def add(W, x):
    """Reduced basis of the span. Pivot positions decrease."""
    for v in W:
        if x >> (v.bit_length() - 1) & 1:
            x ^= v
    if not x:
        return W
    flag = 1 << (x.bit_length() - 1)
    return tuple(sorted([v ^ x if v & flag else v for v in W] + [x], reverse=True))


def basis(word):
    W = ()
    for x in word:
        W = add(W, x)
    return W


def identity(k):
    return tuple(1 << i for i in range(k))


def symmetric(k):
    cells = list(combinations(range(k), 2)) + [(i, i) for i in range(k)]
    for mask in range(1 << len(cells)):
        rows = [0] * k
        for b, (i, j) in enumerate(cells):
            if mask >> b & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        yield tuple(rows)


def block_order(cuts, perm, rev):
    ordered = []
    for a in perm:
        block = [i for i, j in enumerate(cuts) if j == a]
        ordered.extend(reversed(block) if rev[a] else block)
    return tuple(ordered)


@cache
def patterns(n, k):
    """Guess permutation, signs and singleton flags before length choices."""
    result = []
    for l in range(1, min(n, 4*k + 5)+1):
        for perm in permutations(range(l)):
            pos = list(map(perm.index, range(l)))
            for sizes in product((1, 2), repeat=l):
                # Use length two temporarily for each nonsingleton.
                if sum(sizes) > n or (sum(sizes) < n and max(sizes) == 1):
                    continue
                cuts = tuple(a for a, m in enumerate(sizes) for _ in range(m))
                for rev in product(*(range(m) for m in sizes)):
                    dummy = block_order(cuts, perm, rev)
                    if any(cuts[i] != cuts[i+1] and
                           abs(dummy.index(i) - dummy.index(i+1)) == 1
                           for i in range(len(dummy)-1)):
                        continue
                    delta = tuple((rev[a] << a) |
                                  sum(1 << b for b in range(l)
                                      if (a-b)*(pos[a]-pos[b]) < 0)
                                  for a in range(l))
                    result.append((perm, rev, sizes, delta))
    return result


def scan(word, B, C):
    """All maximal signed blocks. Return multiplicity and a representative."""
    k = len(C)
    n = len(word)
    total = 0
    sample = None
    for perm, rev, sizes, delta in patterns(n, k):
        l = len(perm)
        offset = len(B) + k
        F = B + tuple(r << len(B) for r in C) + tuple(r << offset for r in delta)
        # Key records last block, length capped at two, and span.
        states = {(-1, 0, ()): (1, (), ())}
        for i, u in enumerate(word):
            next_states = {}
            for (a, length, W), (count, cuts, labels) in states.items():
                options = []
                if a >= 0 and sizes[a] == 2:
                    options.append((a, 2))
                if a+1 < l and (a == -1 or length == sizes[a]):
                    options.append((a+1, 1))
                for j, length2 in options:
                    if n-i-1 < sizes[j] - length2 + sum(sizes[j+1:]):
                        continue
                    for v in range(1 << k):
                        x = u | (v << len(B)) | (1 << (offset+j))
                        y = apply(F, x)
                        if any(dot(row, y) for row in W):
                            continue
                        key = j, length2, add(W, x)
                        old = next_states.get(key, (0,))[0]
                        next_states[key] = (old+count, cuts+(j,), labels+(v,))
            states = next_states
            if not states:
                break
        for (a, length, _), (count, cuts, labels) in states.items():
            if a == l-1 and length == sizes[a]:
                total += count
                sample = block_order(cuts, perm, rev), labels
    return total, sample


def insert(T, k, rank=False):
    order = ()
    labels = {}
    C = identity(k)
    for new in range(len(T)):
        ref = order + (new,)
        B = C + (1 << (k+1), 1 << k)
        word = tuple(labels[i] | (T[new][i] << k) for i in order) + (1 << (k+1),)
        for C in symmetric(k) if rank else [identity(k)]:
            total, witness = scan(word, B, C)
            if total:
                break
        else:
            return 0
        move, v = witness
        order = tuple(ref[i] for i in move)
        labels = dict(zip(ref, v))
        assert all(dot(apply(C, labels[i]), labels[j]) == T[j][i]
                   for i, j in combinations(order, 2))
    return total


def tournament(n, bits):
    T = [[0] * n for _ in range(n)]
    for t, (i, j) in enumerate(combinations(range(n), 2)):
        T[i][j] = (bits >> t) & 1
        T[j][i] = 1 - T[i][j]
    return T


def direct_count(T, k):
    # Distinct outdegrees characterize transitive tournaments.
    n = len(T)
    total = 0
    for label in product(range(1 << k), repeat=n):
        score = [0] * n
        for i, j in combinations(range(n), 2):
            winner = i if T[i][j] ^ dot(label[i], label[j]) else j
            score[winner] += 1
        total += len(set(score)) == n
    return total


def direct_minimum(T):
    n = len(T)
    best = n
    for p in permutations(range(n)):
        M = [sum(1 << j for j in range(n) if i != j and
                 T[p[i]][p[j]] == int(i > j)) for i in range(n)]
        for d in range(1 << n):
            best = min(best, len(basis(row | (d & (1 << i)) for i, row in enumerate(M))))
    return best


def test_scans(rng):
    for n in range(1, 7):
        bound = 1 << comb(n, 2)
        inputs = range(bound) if n <= 4 else rng.sample(range(bound), 8 if n == 5 else 2)
        if n >= 5:
            # Include a transitive case and an inversion of a non-interval.
            inverse = sum(1 << t for t, (i, j) in enumerate(combinations(range(n), 2))
                          if i % 2 == j % 2 == 0)
            inputs = sorted(set(inputs) | {0, inverse})
        budgets = range(3)
        counts = 0
        for b in inputs:
            T = tournament(n, b)
            if n <= 4:
                best = direct_minimum(T)
            for k in budgets:
                got = insert(T, k)
                assert got == direct_count(T, k), (n, k, b, got)
                counts += got
                if n <= 4:
                    assert bool(insert(T, k, True)) == (best <= k), (n, k, b)
        print(f"n={n}: {len(inputs)*len(budgets)} counts checked, {counts} valid label lists.")
    print("All tournament minimum rank decisions agree through n=4 for k=0,1,2.")


def compress(word, t):
    lifted = tuple(2*u+1 for u in word)
    d = len(basis(lifted))
    W = ()
    kept = []
    for i, u in enumerate(lifted):
        new = add(W, u)
        if new != W:
            kept.append(word[i])
            W = new
        if len(W) == d:
            if t == 1:
                return tuple(kept)
            return compress(word[:i], t) + (word[i],) + compress(word[i+1:], t-1)
    return ()


def accepts(word, loops, marks):
    """Nondeterministically try every possible cut between slots."""
    ends = {0}
    for i, S in enumerate(loops):
        nxt = set()
        for j in ends:
            while True:
                nxt.add(j)
                if j == len(word):
                    return True
                if i < len(marks) and word[j] == marks[i]:
                    nxt.add(j+1)
                if word[j] not in S:
                    break
                j += 1
        ends = nxt
    return len(word) in ends



def test_patterns(rng):
    """Extract patterns from successful scans and independently test deletions.

    An oracle tests transitivity after the proposed inversions via scores.
    We construct the loop witnesses by enumerating elements of each span.
    """
    scans = filled = omitted = 0

    def order_after(word, labels):
        n = len(word)
        degree = [0] * n
        for i, j in combinations(range(n), 2):
            flipped = dot(apply(B, word[i]), word[j]) ^ dot(labels[i], labels[j])
            degree[j if flipped else i] += 1
        if len(set(degree)) == n:
            return sorted(range(n), key=lambda i: -degree[i])

    def loop(W, a):
        choices = {}
        all_vectors = [0]
        for x in W:
            all_vectors += [y ^ x for y in all_vectors]
        for y in all_vectors:
            if y >> offset == 1 << a and all(dot(apply(F, y), x) == 0 for x in W):
                u = y % (1 << len(B))
                choices[u] = (y >> len(B)) % (1 << k)
        assert all(x ^ y ^ z in choices for x, y, z in product(choices, repeat=3))
        return choices

    for k in (0, 1):
        B = identity(k) + (1 << (k+1), 1 << k)
        offset = len(B) + k
        cases = (product(range(4), repeat=4) if k == 0 else
                 (tuple(rng.choices(range(8), k=5)) for _ in range(100)))
        for word in cases:
            for labels in product(range(1 << k), repeat=len(word)):
                order = order_after(word, labels)
                if order is None:
                    continue
                scans += 1
                # Recover blocks independently from the actual final order.
                pos = list(map(order.index, range(len(word))))
                cuts = [0]
                for p, q in zip(pos, pos[1:]):
                    cuts.append(cuts[-1] + (abs(p-q) != 1))
                l = cuts[-1] + 1
                first = [cuts.index(i) for i in range(l)]
                delta = []
                for a, i in enumerate(first):
                    sign = (i+1 < len(word) and cuts[i+1] == a and pos[i] > pos[i+1])
                    delta.append((sign << a) | sum(1 << b for b, j in enumerate(first)
                                                  if (pos[i]-pos[j]) * (i-j) < 0))
                F = B + tuple(x << len(B) for x in identity(k)) + tuple(x << offset for x in delta)
                W, a = (), 0
                loops, marks = [loop(W, a)], []
                for u, v, b in zip(word, labels, cuts):
                    x = u | (v << len(B)) | (1 << (offset+b))
                    X = add(W, x)
                    assert a == b or X != W
                    if X != W:
                        W, a = X, b
                        marks.append((u, v))
                        loops.append(loop(W, a))
                assert len(loops) <= 6*(k+1)+2
                markers = [u for u, v in marks]
                assert accepts(word, loops, markers)
                # Omit selected marks before reading arbitrary loop letters.
                sample = []
                for a, choices in enumerate(loops):
                    if choices:
                        repeat = rng.randrange(4)
                        sample.extend(rng.choices(list(choices.items()), k=repeat))
                        filled += repeat
                    if a < len(marks):
                        if rng.getrandbits(1):
                            sample.append(marks[a])
                        else:
                            omitted += 1
                u = tuple(x for x, _ in sample)
                v = tuple(y for _, y in sample)
                assert accepts(u, loops, markers)
                assert order_after(u, v) is not None
    print(f"{scans} successful scans, {filled} sampled loop letters, {omitted} omitted marks.")


def affine_sets(size):
    for m in range(1 << size):
        S = {i for i in range(size) if m >> i & 1}
        if all(x ^ y ^ z in S for x, y, z in product(S, repeat=3)):
            yield S


def shorter(word, t):
    short = compress(word, t)
    d = len(basis(2*u+1 for u in word))
    assert len(short) <= comb(d+t, t)-1
    rest = iter(word)
    assert all(u in rest for u in short)
    return short


def test_words(rng):
    for size, n, t in [(2, 7, 3), (4, 4, 2)]:
        affine = list(affine_sets(size))
        tests = 0
        for length in range(n+1):
            for word in product(range(size), repeat=length):
                short = shorter(word, t)
                for slots in range(1, t+1):
                    for loops in product(affine, repeat=slots):
                        for marks in product(range(size), repeat=slots-1):
                            assert accepts(word, loops, marks) == accepts(short, loops, marks)
                            tests += 1
        print(f"{tests} exhaustive comparisons on {size} letters, length <= {n}, slots <= {t}.")
    affine = list(affine_sets(8))
    total = accepted = 0
    for _ in range(100):
        word = tuple(rng.randrange(8) for _ in range(200))
        t = rng.randrange(1, 6)
        short = shorter(word, t)
        total += len(short)
        for _ in range(40):
            s = rng.randrange(1, t+1)
            loops = rng.choices(affine, k=s)
            marks = rng.choices(range(8), k=s-1)
            old = accepts(word, loops, marks)
            accepted += old
            assert old == accepts(short, loops, marks)
    print(f"4000 seeded comparisons on 8 letters, {accepted} acceptances, {total}/20000 letters retained.")


if __name__ == "__main__":
    random = Random(341603)
    test_scans(random)
    test_words(random)
    test_patterns(random)
