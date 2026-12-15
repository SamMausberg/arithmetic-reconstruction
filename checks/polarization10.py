"""Check multiplication from every nonaffine scalar table at three small sizes."""
from itertools import product
from collections import Counter


def check(p, m):
    vectors = list(product(range(p), repeat=m))
    index = {v: i for i, v in enumerate(vectors)}
    def add(u, v):
        return tuple((x+y) % p for x, y in zip(u, v))
    def axis(i, s):
        return tuple(s if i == j else 0 for j in range(m))
    shifts = [[index[add(x, axis(i, 1))] for x in vectors] for i in range(m)]
    hist = Counter()
    for f in product(range(p), repeat=len(vectors)):
        # Keep one path for each multiset of differences.
        layers = [{(): f}]
        for _ in range(m*(p-1)+1):
            nxt = {}
            for path, h in layers[-1].items():
                for i in range(path[-1] if path else 0, m):
                    diff = tuple((h[k]-x) % p for k, x in zip(shifts[i], h))
                    if any(diff):
                        nxt[path+(i,)] = diff
            if not nxt:
                break
            layers.append(nxt)
        d = len(layers)-1
        assert d <= m*(p-1)
        hist[d] += 1
        if d < 2:
            coefficients = [f[index[axis(i, 1)]] - f[0] for i in range(m)]
            assert all(f[v] == (f[0]+sum(a*b for a,b in zip(x,coefficients))) % p
                       for v,x in enumerate(vectors))
            continue
        key, last = next(iter(layers[-1].items()))
        c = last[0]
        assert c and all(t == c for t in last)
        g = layers[-3][key[:-2]]
        i,j = key[-2:]
        for s,t in product(range(p), repeat=2):
            u,v = axis(i,s),axis(j,t)
            error = g[index[add(u,v)]] - g[index[u]] - g[index[v]] + g[0]
            assert (error*pow(c,-1,p)) % p == s*t % p
    assert hist[0]+hist[1] == p**(m+1)
    print("prime",p,"inputs",m,"tables",sum(hist.values()),"products recovered",
          sum(v for d,v in hist.items() if d >= 2))


if __name__ == "__main__":
    for p,m in [(2,3),(3,2),(5,1)]:
        check(p, m)
