"""Independent power-basis checks of 6.3 and earlier 16-weight example.

For a diagonal ideal in the Teichmuller power basis, multiply each generator
by every basis element. The smallest valuation in each resulting row gives
the ideal. We use all q rows, not the sufficient redundancy inequalities.
"""
from collections import Counter


def digits(a, p, n):
    for _ in range(n):
        a, b = divmod(a, p)
        yield b
    assert not a


def scales(t, p):
    assert all(p*a >= b for a,b in zip(t,t[1:]+t[:1]))
    return [sum(x*y for x,y in zip(t,digits(j,p,len(t))))
            for j in range(p**len(t))]


def shift(a, b, q):
    # x^q = x, with x^0 = 1 also at zero
    return 1 + (a+b-1) % (q-1) if a+b else 0


def kernel(p, scale, gens):
    q = len(scale)
    out = [None] * q
    for a, v in gens:
        for b, w in enumerate(scale):
            i = shift(a,b,q)
            c = v+w-scale[i]
            assert c >= 0
            if out[i] is None or out[i] > c:
                out[i] = c
    assert out[0] is None and all(c is not None for c in out[1:])
    return out


def factor(p, profile):
    """Peel the least positive coefficient by triangular subtraction."""
    assert profile[0] == 1
    result = []
    while len(profile) > 1:
        d = min(j for j in profile if j)
        result.append(d)
        quot = Counter()
        for a in range(max(profile)+1):
            c = profile[a]-sum(quot[a-i*d] for i in range(1,p))
            assert c >= 0
            if c:
                quot[a] = c
        assert max(quot) + d*(p-1) == max(profile)
        profile = quot
    return sorted(result)


def unrestricted(p):
    u = 2 if p == 2 else 1
    n = p**3
    ideals = []
    profiles = []
    for t in ([u,u,u+2],[u,u+1,u+1]):
        v = scales(t,p)
        gens = [(p**i,t[i]) for i in range(3)]
        ideals.append(kernel(p,[0]*n,gens))
        assert ideals[-1][1:] == [u]*(n-1)
        profile = Counter(v)
        assert factor(p,profile) == t
        profiles.append(profile)
    assert ideals[0] == ideals[1] and sum(ideals[0][1:]) == u*(n-1)
    assert profiles[0] != profiles[1]
    lengths = [n*sum(i*c for i,c in h.items()) for h in profiles]
    assert lengths[0] == lengths[1]
    print("6.3",p,"ranks",n*n,n,"index",lengths[0],"first multiplicities",
          *(n*h[u] for h in profiles))


def paired():
    p, n, h = 3, 8, 120
    q = p**n
    t = [2,5,1,1,2,5,2,1]
    s = [18,1,2,6,18,1,3,6]
    for a, b in ((t,s),(s,t)):
        assert 2*sum(a) <= h
        x = scales(a,p)
        y = scales([h-z for z in b],p)
        ideals = []
        results = []
        for k in (0,4):
            perm = [0]+[1+(j*p**k-1)%(q-1) for j in range(1,q)]
            assert sorted(perm) == list(range(q))
            assert all(perm[perm[i]] == i for i in range(q))
            vals = [v-x[i] for v,i in zip(y,perm)]
            assert min(vals) == 0
            gens = [(perm[p**i], y[p**i]) for i in range(n)]
            ideals.append(kernel(p,x,gens))
            profile = Counter(vals)
            results.append((factor(p,profile),sum(vals)))
        assert ideals[0] == ideals[1]
        assert results[0][0] != results[1][0] and results[0][1] == results[1][1]
        print("earlier 16-weight example", "t" if a == t else "s", q, "ideal rows equal, weights and index",results)


for prime in [2,3,5,7,11,13]:
    unrestricted(prime)
paired()
