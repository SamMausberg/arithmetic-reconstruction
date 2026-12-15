#!/usr/bin/env python3
"""Count close row injections by inserting one row at a time.

Python 3.10+ with assertions enabled. Entries are field elements supporting
arithmetic, multiplication by 0 and 1, and exact equality to zero. Ordinary
integers with modulus p implement prime fields. With p=None use native
arithmetic, for example rational numbers. Elimination avoids division.

The optional oracle enumerates every injection on the small examples. It is
used only to check the parameterized method. It also checks rank invariance
on unmarked coordinates, which need not have identical rows or columns.
"""
from itertools import combinations, permutations, product
from math import comb, perm
from random import Random

if not __debug__:
    raise SystemExit("Assertions are required.")


def independent_indices(rows, p):
    """Indices of a basis chosen from the supplied rows."""
    pivots = {}
    indices = []
    for i, row in enumerate(rows):
        if p == 2:
            v = sum((a & 1) << j for j, a in enumerate(row))
            while v:
                j = v.bit_length()
                if j not in pivots:
                    pivots[j] = v
                    indices.append(i)
                    break
                v ^= pivots[j]
        else:
            v = [a % p for a in row] if p else list(row)
            for j in range(len(v)):
                if v[j] == 0:
                    continue
                if j not in pivots:
                    pivots[j] = v
                    indices.append(i)
                    break
                w = pivots[j]
                v = [w[j]*a-v[j]*b for a, b in zip(v, w)]
                if p:
                    v = [a % p for a in v]
    return indices


def error(A, mapping):
    """Subtract the matrix of the injection; reduce during elimination."""
    assert len(A) == len(mapping)
    M = [list(row) for row in A]
    for row, j in zip(M, mapping):
        row[j] -= 1
    return M


def distance(A, mapping, p):
    return len(independent_indices(error(A, mapping), p))


def mark(rows, t, p):
    """Peel up to t bases. No enumeration of field elements is needed."""
    left = list(range(len(rows)))
    result = set()
    for _ in range(t):
        take = independent_indices((rows[i] for i in left), p)
        if not take:
            break
        result.update(left[j] for j in take)
        left = [i for i in left if i not in result]
    return result


def choices(marked, free, limit):
    """Every marked subset, then a canonical subset of each unmarked size."""
    for h in range(min(limit, len(marked))+1):
        for fixed in combinations(marked, h):
            for b in range(min(limit-h, len(free))+1):
                yield fixed + free[:b], comb(len(free), b)


def coordinates(A, n, ref, r, p):
    M = error(A, ref)
    s = len(independent_indices(M, p))
    assert s <= r+1
    t = 2*(s+r)  # Tighter than the uniform cutoff 4r+2.
    cols = list(zip(*M))
    rows = mark(M, t, p)
    marked = mark(cols, t, p)
    assert len(rows) <= s*t and len(marked) <= s*t
    rows.update(i for i, j in enumerate(ref) if j in marked)
    marked.update(ref[i] for i in rows)
    assert len(rows) <= 2*s*t and len(marked) <= 2*s*t
    unused = set(range(n)) - set(ref)
    return (t, tuple(sorted(rows)), tuple(sorted(set(range(len(A)))-rows)),
            tuple(sorted(unused & marked)), tuple(sorted(unused-marked)))


def at_prefix(A, n, ref, r, p, oracle=None):
    """Count solutions of this prefix, returning one if any exist."""
    t, red, pale, red_unused, pale_unused = coordinates(A, n, ref, r, p)
    result, first = 0, None
    if oracle is not None:
        check_relabelling(A, ref, r, oracle, t, pale, pale_unused, p)
    for I, mult_rows in choices(red, pale, min(len(A), t)):
        old = tuple(ref[i] for i in I)
        for J, mult_cols in choices(red_unused, pale_unused, min(len(I), t-len(I))):
            for image in permutations(old + J, len(I)):
                if any(j not in image for j in J):
                    continue
                if any(i == j for i, j in zip(old, image)):
                    continue
                proposal = list(ref)
                for i, j in zip(I, image):
                    proposal[i] = j
                candidate = tuple(proposal)
                assert len(set(candidate)) == len(A)
                if distance(A, candidate, p) <= r:
                    result += mult_rows*mult_cols
                    if first is None:
                        first = candidate
    if oracle is not None:
        assert result == sum(d <= r for _, d in oracle), (A, n, ref, r, result)
    return result, first


def count(A, n, r, p=None, oracles=None):
    """Return the number and one witness for an m-by-n matrix with m <= n."""
    assert len(A) <= n and all(len(row) == n for row in A)
    if r >= len(A):
        return perm(n, len(A)), tuple(range(len(A)))
    cnt, witness = 1, ()
    for i in range(1, len(A)+1):
        used = set(witness)
        j = i-1 if i-1 not in used else min(set(range(n))-used)
        ref = witness + (j,)
        oracle = None if oracles is None else oracles[i]
        cnt, witness = at_prefix(A[:i], n, ref, r, p, oracle)
        if not cnt:
            assert witness is None
            return 0, None
    return cnt, witness


def injection_matrix(mapping, n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in mapping)


def check_relabelling(A, ref, r, oracle, t, pale, pale_unused, p):
    """Independently move arbitrary anonymous supports to the first positions."""
    mat = injection_matrix(ref, len(A[0]))
    for target, d in oracle:
        changed = {i for i in range(len(target)) if target[i] != ref[i]}
        new = set(target)-set(ref)
        support = set(ref[i] for i in changed) | new
        assert len(changed) <= len(support) <= 2*distance(mat, target, p)
        if d <= r:
            assert len(support) <= t
        if len(support) > t:
            continue
        row_used = tuple(i for i in pale if i in changed)
        col_used = tuple(j for j in pale_unused if j in new)
        rows = dict(zip(row_used, pale[:len(row_used)]))
        cols = {ref[i]: ref[j] for i, j in rows.items()}
        cols.update(zip(col_used, pale_unused[:len(col_used)]))
        moved = list(ref)
        for i in changed:
            moved[rows.get(i, i)] = cols.get(target[i], target[i])
        assert len(set(moved)) == len(target)
        assert distance(A, moved, p) == d, (A, ref, target, moved)


def cases(n, p):
    if n <= (3 if p == 2 else 2):
        for entries in product(range(p or 3), repeat=n*n):
            yield tuple(entries[n*i:n*(i+1)] for i in range(n))
        return
    rng = Random(260000+n+(p or 0))
    identity = injection_matrix(range(n), n)
    yield identity
    yield ((0,)*n,)*n
    yield ((1,)*n,)*n
    yield tuple(tuple(1-a for a in row) for row in identity)
    how_many = {4: 100, 5: 25, 6: 5, 7: 1} if p == 2 else {3: 30, 4: 15, 5: 4}
    for _ in range(how_many[n]):
        yield tuple(tuple(rng.randrange(p or 3) for _ in range(n)) for _ in range(n))
        base = list(identity)
        rng.shuffle(base)
        a, b = [[rng.randrange(p or 3) for _ in range(n)] for _ in range(2)]
        yield tuple(tuple(row[j]+a[j]*b[i] for j in range(n))
                    for i, row in enumerate(base))


def check(n, p):
    queries = pairs = 0
    for A in cases(n, p):
        oracles = {i: [(v, distance(A[:i], v, p)) for v in permutations(range(n), i)]
                   for i in range(1, n+1)}
        pairs += sum(map(len, oracles.values()))
        for r in range(n+1):
            expected = sum(d <= r for _, d in oracles[n])
            actual, v = count(A, n, r, p, oracles)
            assert actual == expected, (n, A, r, actual, expected, p)
            if v is not None:
                assert distance(A, v, p) <= r and len(set(v)) == n
            queries += 1
    print(f"p={p or 0}, n={n}: {pairs} prefix-injection pairs, {queries} exact square counts.")


def check_dense(p):
    # Large supports ensure that distinct rows and columns remain unmarked.
    m, n, r = 16, 25, 2
    ref = tuple(range(m))
    delta = {0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 16, 19, 21, 22}
    A = tuple(tuple(int(i == j)+int(i not in (8, 9) and j in delta)
                    for j in range(n)) for i in ref)
    t, red, pale, fixed, free = coordinates(A, n, ref, r, p)
    assert t == 6 and len(pale) >= 5 and len(free) >= 4
    # At rank two the solutions are precisely the rank-zero and rank-one
    # changes to ref. The two long supports give independent directions.
    answer = 1 + comb(m, 2) + m*(n-m)
    assert at_prefix(A, n, ref, r, p)[0] == answer
    M = [list(row) for row in A]
    M[8][9] += 1
    M[8][24] += 1
    rng = Random(161605)
    for matrix in (A, M):
        oracle = []
        for _ in range(800):
            I = rng.sample(range(m), rng.randrange(1, 7))
            image = rng.sample(I+list(range(m, n)), len(I))
            v = list(ref)
            for i, j in zip(I, image):
                v[i] = j
            oracle.append((v, distance(matrix, v, p)))
        t, _, pale, _, free = coordinates(matrix, n, ref, r, p)
        check_relabelling(matrix, ref, r, oracle, t, pale, free, p)
    print(f"p={p or 0}: dense rank-one case {answer} injections, plus 1600 samples.")


if __name__ == "__main__":
    for p, maximum in ((2, 7), (3, 5), (None, 4)):
        for n in range(1, maximum+1):
            check(n, p)
    for p in (2, 3, None):
        check_dense(p)
    n = 100
    for m in (0, 1, 31, n):
        A = injection_matrix(range(m), n)
        assert count(A, n, 1, 2)[0] == 1 + comb(m, 2) + m*(n-m)
    print("All prefix counts, displacement bounds and relabelling checks passed.")
