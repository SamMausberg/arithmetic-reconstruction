#!/usr/bin/env python3
"""Exact prime-field tests for selecting one principal restriction.

The ordinary oracle enumerates every allowed diagonal. The compression is
computed without the oracle. For every low-rank completion on the retained
indices we check that assigning the reference values at all omitted indices
preserves rank and the binary Gram cost. A separate check verifies that each
omitted row lies in the span of the reference rows at an agreeing basis of pairs.
"""
from itertools import combinations, product
from random import Random

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def basis(rows, p):
    """Positions of an independent spanning subset of rows, by elimination."""
    pivots, selected = {}, []
    for index, row in enumerate(rows):
        a = list(row)
        for j in range(len(a)):
            c = a[j] % p
            if not c:
                continue
            if j not in pivots:
                pivots[j] = [(b * pow(c, -1, p)) % p for b in a]
                selected.append(index)
                break
            a = [(b-c*d) % p for b, d in zip(a, pivots[j])]
    return selected


def rank(rows, p):
    return len(basis(rows, p))


def known_rows(H, order):
    return [[H[i][j] for j in order] for i in order]


def assign(H, diagonal):
    R = [list(row) for row in H]
    for i, value in enumerate(diagonal):
        R[i][i] = value
    return R


def costs(H, p):
    """Rank and, for the binary field, the ordinary dot product dimension."""
    d = rank(H, p)
    alternating = d > 0 and not any(row[i] for i, row in enumerate(H))
    return d, d + int(p == 2 and alternating)


def best(H, D, p):
    return tuple(map(min, zip(*(costs(assign(H, x), p) for x in product(*D)))))


def pivots(H, D, m, p):
    """Find a completion by a maximal disjoint minor, or a small obstruction.

    A None reference signals a certificate of infeasibility in the retained
    submatrix. Compute the maximal disjoint minor by sequential Schur pivots.
    """
    n = len(H)
    active = set(range(n))
    used = []
    # Q is the current Schur residual. On the diagonal it is minus the
    # current prediction, since the supplied data has zero placeholders.
    Q = [list(row) for row in H]
    while True:
        pair = next(((i, j) for i in sorted(active) for j in sorted(active)
                     if i != j and Q[i][j] != 0), None)
        if pair is None:
            break
        i, j = pair
        used.extend(pair)
        active.difference_update(pair)
        if len(used) == 2*m+2:
            return used, None, []
        a = pow(Q[i][j], -1, p)
        for u in active:
            for v in active:
                Q[u][v] = (Q[u][v] - Q[u][j]*a*Q[i][v]) % p
    h = len(used)//2
    x = [options[0] for options in D]
    bad = []
    for i in sorted(active):
        if -Q[i][i] % p in D[i]:
            x[i] = -Q[i][i] % p
        else:
            bad.append(i)
    if h + len(bad) > m:
        return used + bad[:m+1-h], None, []
    ref = assign(H, x)
    d = rank(ref, p)
    assert d <= 3*h + len(bad) <= 3*m
    return used, ref, bad


def reference(H, D, m, p):
    """The linear selection routine also uses this rank approximation."""
    used, ref, _ = pivots(H, D, m, p)
    return (used, None) if ref is None else (None, ref)


def compress(H, D, m, p):
    """Select a principal restriction for the symmetric problem."""
    used, ref, forced = pivots(H, D, m, p)
    if ref is None:
        return used, None, []
    h, n = len(used)//2, len(H)
    # The pivot order interleaves I and J, so these are the pairs up to
    # a fixed permutation of their coordinates.
    pairs = [[row[j] for j in used] for row in H]
    left = sorted(set(range(n))-set(used)-set(forced))
    assert at_rank(pairs, left+forced, p) <= h
    chosen, groups = used + forced, []
    for _ in range(m-h-len(forced)+1):
        selected = [left[i] for i in basis((pairs[j] for j in left), p)]
        chosen.extend(selected)
        left = [i for i in left if i not in selected]
        groups.append(selected)
    assert len(chosen) <= (m+3)**2//4
    return chosen, ref, groups


def at_rank(A, rows, p):
    return rank([A[i] for i in rows], p)


def test(H, D, m, p, optimum):
    keep, ref, groups = compress(H, D, m, p)
    assert len(set(keep)) == len(keep) <= (m+3)**2//4
    small = known_rows(H, keep)
    omit = sorted(set(range(len(H))) - set(keep))
    successes, gram_successes = 0, 0
    for diag in product(*(D[i] for i in keep)):
        rk, gram = costs(assign(small, diag), p)
        if rk > m:
            continue
        assert ref is not None
        successes += 1
        gram_successes += int(gram <= m)
        if not omit:
            continue
        # Compare the full matrix obtained by using the old values outside
        # the kept set. Congruence on labels implies both costs survive.
        full = [list(row) for row in ref]
        for i, x in zip(keep, diag):
            full[i][i] = x
        same = next(group for group in groups if all(ref[i][i] == full[i][i] for i in group))
        pool = [ref[i] for i in same]
        assert rank(pool+[ref[i] for i in omit], p) == rank(pool, p)
        assert all(ref[i] == full[i] for i in same+omit)
        assert costs(full, p) == (rk, gram)
    if optimum is not None:
        assert (successes > 0) == (optimum[0] <= m)
        assert (gram_successes > 0) == (optimum[1] <= m)
    return len(keep), successes, gram_successes


def example(n, entries):
    H = [[0]*n for _ in range(n)]
    for (i, j), x in zip(combinations(range(n), 2), entries):
        H[i][j] = H[j][i] = x
    return H


def small_cases(p, n):
    count = trials = extensions = 0
    rng = Random(11007+n+p)
    critical = [0, 0]
    all_D = [tuple(range(p)) for i in range(n)]
    for entries in product(range(p), repeat=n*(n-1)//2):
        H = example(n, entries)
        cases = [all_D]
        cases.append([tuple(rng.sample(range(p), rng.randrange(1, p+1))) for i in range(n)])
        for D in cases:
            optimum = best(H, D, p)
            count += 1
            smaller = []
            for i in range(n):
                K = [j for j in range(n) if j != i]
                smaller.append(best(known_rows(H, K), [D[j] for j in K], p))
            for which in range(2 if p == 2 else 1):
                m = max(v[which] for v in smaller)
                if m < optimum[which]:
                    critical[which] += 1
                    assert n <= (m+3)**2//4
                    if which == 0:
                        assert n <= 2*m+2
            for m in range(n+1):
                kept, solutions, _ = test(H, D, m, p, optimum)
                trials += 1
                if kept < n:
                    extensions += solutions
    print(f"F{p}, n={n}, {count} instances, {trials} budgets, "
          f"{extensions} strict extensions, rank-critical {critical[0]}"
          + (f", dot-critical {critical[1]}" if p == 2 else ""))


def wheel():
    parts = [0, 0, 1, 1, 2]
    H = [[int(i != j) for i in parts] for j in parts]
    assert best(H, [(0, 1)]*5, 2) == (2, 3)
    for i in range(5):
        sub = known_rows(H, [j for j in range(5) if j != i])
        assert best(sub, [(0, 1)]*4, 2) == (2, 2)
    print("K(2,2,1) has costs (2,3) and every deletion has costs (2,2).")


def large_cases():
    for p in (2, 3):
        H = [[int(i != j) for j in range(30)] for i in range(30)]
        keep, size, gram = test(H, [tuple(range(p))]*30, 2, p, (1, 1))
        assert keep < 30 and size > 1
        print(f"F{p}, 30-vertex clique reduced to {keep}, {size} extending diagonals.")
    H = [[(i+j) % 2 for j in range(40)] for i in range(40)]
    keep, size, gram = test(H, [(0, 1)]*40, 3, 2, (2, 3))
    print(f"F2, K(20,20) reduced to {keep}, {size} rank witnesses, {gram} Gram witnesses.")


if __name__ == "__main__":
    for p, nmax in ((2, 5), (3, 4)):
        for n in range(1, nmax+1):
            small_cases(p, n)
    wheel()
    large_cases()
    print("All rank, Gram cost, critical size and extension tests passed.")
