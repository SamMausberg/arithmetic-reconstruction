#!/usr/bin/env python3
"""Small independent tests of the two-channel construction and its counts.

No packages. Run with Python 3.10+ and assertions enabled. This exhausts
residual choices in the indicated group sizes. The complex tests use
the resulting abstract cost and multiplicity rules, without enumerating
ambient bases of the full construction.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

if not __debug__:
    raise SystemExit("This program requires assertions.")


def price(rows, keep):
    # dim K + |S| - 2 dim(K intersect coordinate S). Rows are independent.
    pivots = {}
    for row in rows:
        v = row & ~keep
        while v:
            p = v & -v
            x = pivots.get(p)
            if x is None:
                pivots[p] = v
                break
            v ^= x
    return keep.bit_count() - len(rows) + 2*len(pivots)


def shape(k):
    r = 2*k-1
    lhs = [(1 << k)-1] + [(1 << i) | (1 << (k+i)) for i in range(k-1)]
    rows = [left | (1 << (r+2*i+j))
            for i, left in enumerate(lhs) for j in range(2)]
    choices = [(mask, price(rows, mask)-r) for mask in range(1 << (2*r+1))]
    assert min(e for _, e in choices) == 0
    assert [s for s, e in choices if not e] == [(1 << (2*r+1))-1]
    return rows, [(s, e) for s, e in choices if e <= 1]


D = (0, 15, 51, 60)
COVER = {z: sum(1 << i for i in range(6) if (z ^ (1 << i)) in D)
         if z not in D else 63 for z in range(64)}


def group(data, public=False):
    bad = 0
    common = 63 if public else 3
    for test in data:
        failed = False
        for z in test:
            if public:
                common &= COVER[z]
                failed |= z not in D
            elif z:
                common &= z if z in (1, 2) else 0
                failed = True
        bad += failed
    return 0 if not bad else 1 if bad == 1 or common else 2


def terminal_check():
    for a, b in product(range(4), repeat=2):
        rows = [a | 4, b | 8]
        assert min(price(rows, s) for s in range(16)) == group([(a,), (b,)])
    print("16 pairs of terminal shifts against all 16 coordinate repairs")


def matrix_check(k, public=False):
    # The projected distance and pure distance lower bound the distance
    # independently of residuals. Keep *all* repairs that could charge 0 or 1.
    # Charge 2 is realized by keeping only the pure side on a path, with
    # both projected blocks full, or by dropping both tests at a public label.
    pure = [15, 51] if public else []
    g = 6 if public else 2
    basic, choices = shape(k)
    w = 4*k-1
    floor = len(pure)+2*(2*k-1)
    masks = [s | (a << g) | (b << (w+g))
             for s in range(1 << g)
             for a, da in choices for b, db in choices
             if price(pure, s)-len(pure)+da+db <= 1]
    if public:
        # Both public actual values are covered, since adding w is equivalent
        # to adding u modulo D and the U-sum ranges over its whole plane.
        errors = [(z << 2, x, y << 2) for z in range(16)
                  for x, y in product(range(4), repeat=2)]
        upper_repair = 0
    else:
        errors = list(product(range(4), repeat=k))
        upper_repair = (1 << (2*w+g))-1
    sides = []
    for c in range(2):
        sides.append({e: [(row << (g+c*w)) | e[i//2]
                          for i, row in enumerate(basic)] for e in errors})
    for a, b in product(errors, repeat=2):
        rows = pure + sides[0][a] + sides[1][b]
        assert price(rows, upper_repair) == floor+2
        direct = min([2] + [price(rows, s)-floor for s in masks])
        assert direct == group([a, b], public), (a, b, direct)
    print(len(errors)**2, "residual pairs at",
          "the public label" if public else f"arity {k}",
          "with", len(masks), "potentially cheaper coordinate spaces per pair")


@lru_cache(None)
def component(arities):
    # Two channels have the same arities. Terminal groups use (1,).
    dp = {(0, 0, 3): 1}
    for channel in range(2):
        for arity in arities:
            choices = Counter()
            for test in product(range(4), repeat=arity):
                axes = 3
                for z in test:
                    axes &= (3, 1, 2, 0)[z]
                choices[test[0] << (2*channel), int(any(test)), axes] += 1
            nxt = Counter()
            for (x, bad, axes), mult in dp.items():
                for (y, more, keep), wt in choices.items():
                    nxt[x ^ y, min(2, bad+more), axes & keep] += wt*mult
            dp = nxt
    result = Counter()
    for (x, bad, axes), mult in dp.items():
        cost = 0 if not bad else 1 if bad == 1 or axes else 2
        result[x, cost] += mult
    assert sum(result.values()) == 4**(2*sum(arities))
    return result


@lru_cache(None)
def public_component(x, y, mismatch):
    principal = [(3*mismatch) ^ (((x >> s) & 3) << 2) ^ (((y >> s) & 3) << 4)
                 for s in (0, 2)]
    result = Counter()
    for a, b, c, d in product(range(4), repeat=4):
        e = [(principal[0], a, b << 2), (principal[1], c, d << 2)]
        result[group(e, True)] += 1
    return result


def groups(R, left):
    return ([(1,)]*left + [(2,)+(3,)*((left+1)//2), (2,)+(3,)*(left//2),
                            (2, 1)] + [(2,)]*(R-3))


def count_dp(R, lu, lv):
    dp = {(0, 0, 0): 1}
    for side, left in enumerate((lu, lv)):
        for arities in groups(R, left):
            nxt = Counter()
            for (u, v, cost), mult in dp.items():
                for (w, c), num in component(arities).items():
                    if c+cost <= 2:
                        x, y = (u, v ^ w) if side else (u ^ w, v)
                        nxt[x, y, c+cost] += num*mult
            dp = nxt
    totals = Counter()
    for (u, v, cost), mult in dp.items():
        for mismatch in range(2):
            for c, num in public_component(u, v, mismatch).items():
                totals[mismatch, c+cost] += num*mult
    assert totals[0, 0] == 1 and not totals[1, 0] and not totals[1, 1]
    return totals[1, 2]


def count_closed(R, lu, lv):
    # In each nonpublic group, h counts ways to put the whole plane sum
    # in one test of one channel. A counts ways to get that sum in one
    # channel with no restriction on the other residuals in the channel.
    h = []
    A = []
    for left in (lu, lv):
        arities = groups(R, left)
        h.extend(sum(4**(k-1) for k in group) for group in arities)
        A.append(sum(4**(sum(group)-1) for group in arities))
    u, v = A
    return (16+sum(h))**2 - sum(x*x for x in h) + u*u+v*v+8*u+2*v


def counts():
    cnt = 0
    for R in (4, 5, 8):
        for lu, lv in product(range(1, 8), repeat=2):
            q = count_dp(R, lu, lv)
            assert count_closed(R, lu, lv) == q, (R, lu, lv, count_closed(R, lu, lv), q)
            cnt += 1
    print(cnt, "two-channel networks, dynamic count equals closed formula")
    print("R=4, left side sizes 2 and 3, q =", count_dp(4, 2, 3))


def cube(n, faces, allowed, witness_count, q):
    """Compare the marked costs, tournament deficits and optimal answers.

    An answer class (y,h,d) has decoded pair (y,h) and nonzero free
    data exactly at the positions of d. Each class has weight
    (q-1)**|d|, including the unique marked representative for d=0.
    """
    words = range(1 << n)
    proposed = list(product(words, range(witness_count)))
    charge = {(y,h): 2*(n-y.bit_count()) if (y,h) in allowed else 4*n+1
              for y,h in proposed}
    prices, opt, answers = [], [], []
    for s in words:
        rank = max(f.bit_count() for f in faces if s & f == f)
        costs = {(y,h): charge[y,h] + 2*(s ^ y).bit_count()
                 for y,h in proposed}
        deficits = {(y,h): (s & ~y).bit_count() for y,h in allowed}
        for pair, loss in deficits.items():
            assert costs[pair] == 2*n - 2*s.bit_count() + 4*loss
        best, lost = min(costs.values()), min(deficits.values())
        prices.append(best)
        assert best - prices[0] == 2*s.bit_count() - 4*rank
        assert lost - s.bit_count() == -rank
        marked = {pair for pair in proposed if costs[pair] == best}
        assert marked == {pair for pair in allowed if deficits[pair] == lost}
        assert marked == {(y,h) for y,h in allowed if (s & y).bit_count() == rank}
        opt.append(marked)
        answers.append({(y,h,d) for y,h in marked for d in words
                        if (s ^ y) & d == d})

    # Check each ordered pair, including x=b for counts at one question.
    for x, b in product(words, repeat=2):
        slope = 2*(x ^ b).bit_count()
        assert abs(prices[b]-prices[x]) <= slope
        assert (answers[x] <= answers[b]) == (prices[b] == prices[x]+slope)
        common = answers[x] & answers[b]
        actual = sum((q-1)**d.bit_count() for y,h,d in common)
        predicted = sum(q**((x ^ y) & (b ^ y)).bit_count()
                        for y,h in opt[x] & opt[b])
        assert predicted == actual

    by_signature = Counter()
    for i in range(n):
        assert opt[1 << i] == {(y,h) for y,h in allowed if y >> i & 1}
    for y,h,d in set.union(*(answers[1 << i] for i in range(n))):
        sig = sum(1 << i for i in range(n) if (y,h,d) in answers[1 << i])
        assert sig == y & ~d
        by_signature[sig] += (q-1)**d.bit_count()
    for s in range(1, 1 << n):
        actual = sum(mult for sig, mult in by_signature.items() if sig & s == s)
        predicted = sum(q**((s ^ y).bit_count()) for y,h in allowed if s & y == s)
        assert predicted == actual
        assert bool(by_signature[s]) == bool(predicted) == (s in faces)


def complexes(n):
    full = (1 << n)-1
    cnt = 0
    q = count_dp(4, 2, 3)
    for code in range(1, 1 << full):
        facets = [i+1 for i in range(full) if code >> i & 1]
        if any(x != y and x & y == x for x in facets for y in facets):
            continue
        if any(not any(f >> i & 1 for f in facets) for i in range(n)):
            continue
        cnt += 1
        faces = {s for s in range(full+1) if any(s & f == s for f in facets)}
        cube(n, faces, {(f,0) for f in facets}, 1, q)
        # Verifier variant with two witnesses on odd faces, one on even.
        permits = {(f,h) for f in faces for h in (0,1) if not h or f.bit_count()%2}
        cube(n, faces, permits, 2, q)
    print(cnt, f"labelled complexes on {n} vertices, facets and verifier",
          f"with {2*cnt*(1<<n)} prices and marked minimizer sets,",
          f"{2*cnt*(1<<n)**2} ordered pairs, all singleton intersections and signatures")


if __name__ == "__main__":
    counts()
    for n in range(1, 5):
        complexes(n)
    terminal_check()
    for k in (1, 2, 3):
        matrix_check(k)
    matrix_check(3, public=True)
