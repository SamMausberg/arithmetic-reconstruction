"""Verify the fixed rank-r lower bound using integer arithmetic.

Each single operation has a shared denominator and a predetermined input list.
Exact checks force the membership of all served cups during preparation and
the last round. Cleanup allows every tie on the B side and charges one unit of
rounding budget per productive step. The simulation checks
each operation, including every step of cleanup.
"""
from math import lcm
from itertools import combinations


def check(n, r):
    assert n % (r - 1) == 0 and r >= 2 and n > r
    scale = lcm(*range(r, n + 1), 2 * r)
    harmonic = sum(scale // k for k in range(r, n + 1))
    L = harmonic // scale - 1
    den = harmonic - scale // (2 * r)
    indices = list(range(2*n))
    steps = 0
    a, b = [0]*n, [0]*n
    for h in range(L):
        alpha = (h+1)*scale
        assert 0 < alpha < den
        for pos in range(0, n, r-1):
            assert not any(b)
            assert a == [(h + (i < pos))*den for i in range(n)]
            target = list(range(pos, pos+r-1))
            for k in range(n, r-1, -1):
                steps += 1
                charge = target if k == r else list(range(r-1))
                u, v = a.copy(), b.copy()
                for i in charge:
                    u[i] += den
                assert alpha % k == 0
                for i in range(n-k, n):
                    v[i] += alpha // k
                v[n-k] += den-alpha
                assert sum(v)-sum(b) == den
                assert sum(u)-sum(a) == (r-1)*den
                assert all(0 <= x-y <= den for x,y in zip(u+v,a+b))
                if k > r:
                    assert max(v) == v[n-k] and v.count(max(v)) == 1
                    assert sorted(v)[-2] < min(u[i] for i in charge)
                    assert min(u[i] for i in charge) > max(u[r-1:])
                    served = charge + [n+n-k]
                else:
                    assert min(v[-r:]) > max(u+v[:-r])
                    served = list(range(2*n-r, 2*n))
                if n <= 12:
                    weights = u+v
                    optimum = sum(weights[i] for i in served)
                    for S in combinations(indices, r):
                        if S[-1] >= n and list(S) != served:
                            assert sum(weights[i] for i in S) < optimum
                for i in served:
                    if i < n:
                        u[i] = max(0, u[i]-den)
                    else:
                        v[i-n] = max(0, v[i-n]-den)
                a, b = u, v
            assert a == [(h + (i < pos+r-1))*den for i in range(n)]
            assert max(b) < (h+1)*den
            budget = sum((f+den-1)//den for f in b)
            assert budget <= n*(h+1)
            for _ in range(n*(h+1)):
                steps += 1
                assert min(a[i]+den for i in target) > max(max(a),max(b))
                idx = b.index(max(b))
                before = (b[idx]+den-1)//den
                b[idx] = max(0,b[idx]-den)
                after = (b[idx]+den-1)//den
                assert before-after == int(budget > 0)
                budget -= before-after
            assert budget == 0 and not any(b)
    assert sum(a+b) == n*L*den
    print(f"r={r} m={2*n} levels={L} rounds={steps} final total={n*L}")


if __name__ == "__main__":
    for dimensions in [(12,2),(24,3),(48,2),(96,2),(96,3),(96,4),(96,7)]:
        check(*dimensions)
