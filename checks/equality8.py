"""Exhaust §15 on chains u^h N ⊂ L ⊂ M ⊂ N for N = ((Z/p^r)[[u]])^d.

Enumerate all submodules, without imposing the two Breuil operators.  Work
modulo u^h except when calculating M/uM, which requires one more digit.
"""
from itertools import combinations, combinations_with_replacement


def increasing(x):
    return all(a <= b for a, b in zip(x, x[1:]))


def tail(x, t):
    return sum(max(0, i - t) for i in x)


def norm2(x):
    return sum(i * i for i in x)


def test(p, r, d, h):
    modulus, n = p ** r, r * d
    q, size = p ** n, p ** (n * h)
    N = frozenset(range(size))
    logp = {p ** j: j for j in range(n * (h + 1) + 1)}

    # Use base p^r, listing the d coefficients at u^0 first, then u^1, etc.
    powers = [modulus ** i for i in range(d * h)]
    digits = [tuple((x // a) % modulus for a in powers) for x in range(size)]
    add = [[sum(((a + b) % modulus) * m for a, b, m in zip(x, y, powers))
            for y in digits] for x in digits]
    scale = [list(range(size))]
    for _ in range(p - 1):
        scale.append([add[x][y] for x, y in enumerate(scale[-1])])
    shift = [[x * q ** i % size for x in range(size)] for i in range(h + 1)]

    # Every finite quotient has a filtration by simple factors of order p.
    # To add one such factor, both px and ux must already be present.
    zero = frozenset([0])
    modules, seen = [zero], {zero}
    for A in modules:
        used = set(A)
        for x in range(size):
            if x in used or scale[p - 1][x] not in A or shift[1][x] not in A:
                continue
            B = A.union(add[y][s[x]] for s in scale[:p - 1] for y in A)
            used.update(B)
            assert len(B) == p * len(A)
            if B not in seen:
                modules.append(B)
                seen.add(B)
    assert N in seen

    def profile(A, B):
        # E_i is log_p of the number of residues u^i B modulo A.
        E = [logp[len(B)] - logp[sum(row[x] in A for x in B)] for row in shift]
        return tuple(sum(y - z >= k for y, z in zip(E, E[1:]))
                     for k in range(n, 0, -1))

    cuts = strict_gaps = both_tied = lifts = chains = splits = 0
    answers = {L: {} for L in modules}
    U = [frozenset(row) for row in shift]
    full_profiles = {L: profile(L, N) for L in modules}
    for M in modules:
        a = full_profiles[M]
        # Modulo uM, an element is determined by its first coefficient
        # and the residue of its remaining h coefficients modulo M.
        coset = {}
        for x in range(size):
            if x not in coset:
                coset.update((add[x][y], x) for y in M)
        classes = {x: {(x % q, coset[x // q + y * (size // q)])
                       for y in range(q)} for x in M}

        def image(S):
            return set().union(*(classes[x] for x in S))

        V = [image(M & S) for S in U] + [{(0, 0)}]
        assert len(V[0]) == q
        for L in modules:
            if not L <= M:
                continue
            chains += 1
            b, c = profile(L, M), full_profiles[L]
            Q = [frozenset(x for x in M if row[x] in L) for row in shift]
            P = [image(S) for S in Q] + [{(0, 0)}]  # P[-1] is zero
            inter = [[logp[len(v & w)] for w in P] for v in V]
            pairs, loss = [], [0] * (2 * h + 1)
            for i in range(h + 1):
                for j in range(h + 1):
                    copies = (inter[i][j] - inter[i + 1][j]
                              - inter[i][j - 1] + inter[i + 1][j - 1])
                    assert copies >= 0
                    pairs.extend([(i, j)] * copies)
                    gap = inter[i][j] - logp[len(image(U[i] & Q[j]))]
                    assert gap >= 0
                    loss[i + j] += gap
            assert tuple(sorted(i for i, j in pairs)) == a
            assert tuple(sorted(j for i, j in pairs)) == b
            z = sorted(i + j for i, j in pairs)
            aligned = tuple(x + y for x, y in zip(a, b))
            assert norm2(c) == norm2(z) + 2 * sum(loss)
            lifts += int(any(loss))
            D = {}
            for s in range(h + 1):
                for j in range(h + 1):
                    T = frozenset(x for x in U[s] if shift[j][x] in L)
                    first = (logp[len(M)] + logp[len(T & M)]
                             - logp[len(U[s] & M)] - logp[len(Q[j])])
                    second = logp[len(T)] - logp[len(T & M)]
                    assert first >= 0 and second >= 0
                    D[s, j] = first + second
                    assert D[s, j] == tail(a, s) + tail(b, j) - tail(c, s + j)
            for t in range(2 * h + 1):
                assert tail(c, t) - tail(z, t) == loss[t]
                assert tail(aligned, t) - tail(c, t) == min(
                    D[i, t-i] for i in range(max(t - h, 0), min(h, t) + 1))
            for k in range(1, n + 1):
                cuts += 1
                common = any(tuple(sorted(i for i, j in group)) == a[-k:]
                             and tuple(sorted(j for i, j in group)) == b[-k:]
                             for group in combinations(pairs, k))
                assert sum(z[-k:]) <= sum(c[-k:]) <= sum(aligned[-k:])
                assert common == (sum(c[-k:]) == sum(aligned[-k:]))
                if k < n and a[-k] != a[-k-1] and b[-k] != b[-k-1]:
                    strict_gaps += 1
                    assert common == (inter[a[-k]][b[-k-1]] == 0)
                if k < n and a[-k] == a[-k-1] and b[-k] == b[-k-1]:
                    both_tied += 1
            if aligned == c:
                assert a not in answers[L]
                answers[L][a] = M

    # Independently reconstruct every possible intermediate for fixed endpoints.
    for L in modules:
        c = full_profiles[L]
        for a in combinations_with_replacement(range(c[-1] + 1), n):
            b = tuple(x - y for x, y in zip(c, a))
            if b[0] < 0 or not increasing(b):
                continue
            result = zero
            for i, j in zip(a, b):
                T = [x for x in U[i] if shift[j][x] in L]
                result = frozenset(add[x][y] for x in result for y in T)
            assert answers[L].pop(a) == result
            splits += 1
        assert not answers[L]
    return len(modules), chains, cuts, strict_gaps, both_tied, lifts, splits


if __name__ == '__main__':
    print('modulus rank depth modules chains cuts strict-gaps both-tied nonzero-loss aligned')
    totals = [0] * 7
    for case in [(2, 1, 2, 3), (2, 1, 3, 2), (2, 2, 1, 4), (2, 2, 2, 2),
                 (2, 3, 1, 3), (3, 2, 1, 2)]:
        p, r, d, h = case
        counts = test(*case)
        print(p ** r, d, h, *counts)
        totals = [a + b for a, b in zip(totals, counts)]
    print('totals', *totals)
