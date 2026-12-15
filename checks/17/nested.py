"""Integer verification of the two-cup block construction.

d=num/den, scaling every height by 2*den. The prescribed input list is
computed solely from p, j, k and the parameters, never from the fills.
Greedy uniqueness is checked directly by scanning positive weight classes.
"""
from itertools import combinations


def verify(r, num=1, den=3):
    assert 0 < 2*num < den
    unit = 2*den
    d = 2*num
    f = [0]*(2*r)
    rounds = 0
    for p in range(1,r):
        for t in range(2*p-1):
            rounds += 1
            chosen = set()
            x = [0]*len(f)
            for k in range(1,p+1):
                j, odd = divmod(p+k-t, 2)
                if odd or not 1 <= j <= k:
                    continue
                off = 2*(k-1)
                assert not any(x[off:off+4])
                a = d*(p+1-k)
                delta = d if j == k else min(a,den)
                x[off:off+4] = [delta,delta,den,den]
                chosen.update((off+2,off+3))
            for i in range(0,2*r,2):
                if x[i] == 0:
                    x[i] = unit
                    chosen.add(i)
                assert x[i] + x[i+1] <= unit
            w = [a+b for a,b in zip(f,x)]
            capacities = list(range(1,r+1))
            expected = set()
            for weight in sorted(set(w),reverse=True):
                eligible = [i for i,z in enumerate(w)
                            if z == weight and min(capacities[i//2:]) > 0]
                for i in eligible:
                    for j in range(i//2,r):
                        capacities[j] -= 1
                # Every eligible cup of this weight can be taken simultaneously.
                assert min(capacities) >= 0
                expected.update(eligible)
            assert expected == chosen and len(chosen) == r
            if r <= 6:
                best = sum(w[i] for i in chosen)
                for S in combinations(range(2*r),r):
                    if set(S) != chosen and all(i//2 >= j for j,i in enumerate(S)):
                        assert sum(w[i] for i in S) < best
            f = [max(0,z-unit) if i in chosen else z for i,z in enumerate(w)]
        assert f == [d*max(0,p-i//2) for i in range(2*r)]
    assert rounds == (r-1)**2
    assert max(f) == d*(r-1) and sum(f) == d*r*(r-1)
    print(f"r={r} m={2*r} d={num}/{den} rounds={rounds} "
          f"max={max(f)/unit:g} total={sum(f)/unit:g}")


if __name__ == '__main__':
    for r in (2,3,4,5,6,8,16,24,32):
        verify(r)
    for r in (6,16,32):
        verify(r,49,100)
