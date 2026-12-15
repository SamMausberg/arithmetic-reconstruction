"""Checks the numerical prefix bound and the saturation controllability criterion.

Run beside check_four.py with Python 3.11+.  One independent calculation uses
coefficient vectors of truncated series, the other uses only residue matrices.
"""
from check_four import Field, saturate
from random import Random
from itertools import combinations_with_replacement


def prefix(p, tau, d):
    n = len(tau)
    assert len(d) == n
    s = [[0]*n for _ in range(n)]
    s[0] = [d[0]]*n
    for i in range(1, n):
        loss = 0
        for j in range(i, n):
            if j > i:
                loss += max(0, tau[j]-d[j-1])
            s[i][j] = min(d[j]-loss,
                          tau[i] + max(p*s[k][j-1]-tau[k] for k in range(i)))
    return [s[i][i] for i in range(n)], s


def linear_check(k, tau, d, F):
    """Theorem 3 in the diagonal case. F is given as sparse rows."""
    basis = {}
    n = len(tau)
    for i in range(n):
        if d[i] == tau[i]:
            k.reduce(basis, {i: 1})
    G = [{} for _ in range(n)]
    for i in range(n):
        for j, v, c in F[i]:
            if tau[i]+v == tau[j]:
                k.inc(G[i], j, c)

    for t in sorted(set(tau)):
        block = [i for i in range(n) if tau[i] == t]
        for _ in range(len(block)):
            for i in block:
                if i not in basis:
                    continue
                image = {}
                for j, c in list(basis[i].items()):
                    if tau[j] != t:
                        continue
                    for h, value in G[j].items():
                        k.inc(image, h, k.mul[value][k.frob[c]])
                k.reduce(basis, image)
        if any(i not in basis for i in block):
            return False
        for i in block:
            k.reduce(basis, G[i].copy())
    return True


def test_control():
    rng = Random(24082026)
    for p in (2, 3, 5):
        k = Field(p)
        passed = 0
        trials = 2500
        for _ in range(trials):
            n = rng.randint(2, 7)
            tau = tuple(sorted(rng.randrange(5) for i in range(n)))
            d = tuple(tau[i]+rng.randrange(rng.choice([1, 3])) for i in range(n))
            F = [[] for i in range(n)]
            for i in range(n):
                for j in range(n):
                    if rng.randrange(4):
                        e = max(0, d[j]-p*d[i], tau[j]-tau[i]) + rng.choice([0, 0, 1])
                        F[i].append((j, e, rng.randrange(1, k.q)))
            actual = saturate(k, F, d, max(d)+1)
            yes = linear_check(k, tau, d, F)
            assert yes == (actual == tau), (p, tau, d, F, actual, yes)
            passed += int(yes)
        print("residue test", p, "trials", trials, "positive", passed, "negative", trials-passed,
              flush=True)


def test_prefix():
    rng = Random(22092026)
    for p in (2, 3, 5):
        k = Field(p)
        count = beyond = improved = 0
        for n in range(4, 9):
            for _ in range(450):
                d = tuple(sorted(rng.randint(0, 7) for _ in range(n-1)))
                d = d+(p*d[-1]+rng.randrange(1, 6),)
                F = [[] for _ in d]
                for i in range(n):
                    for j in range(n):
                        e = max(0, d[j]-p*d[i]) + rng.randrange(5)
                        if rng.randrange(3):
                            F[i].append((j, e, rng.randrange(1, k.q)))
                        if rng.randrange(6) == 0:
                            F[i].append((j, e+1, rng.randrange(1, k.q)))
                tau = saturate(k, F, d, d[-1]+1)
                diagonal, s = prefix(p, tau, d)
                assert tuple(diagonal) == d, (p, tau, d, s, F)
                if tau[-1]-tau[-2] < d[-1]-p*d[-2]:
                    beyond += 1
                if max(p*s[i][n-2]-tau[i] for i in range(n-1)) < p*d[-2]-tau[1]:
                    improved += 1
                count += 1
        print("all prefix inequalities", p, count, "beyond ordinary chain", beyond,
              "stronger than old final bound", improved, flush=True)


if __name__ == "__main__":
    test_control()
    test_prefix()
