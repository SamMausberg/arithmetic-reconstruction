"""Exhaustive tests for §9.2. Construct the lattices by lifting W, not M.

At level j, W_j is uniquely specified by a subspace of W_{j-1}/pW_{j-1}
disjoint from F. Conversely each such sequence comes from W_N; take its
annihilator modulo p^N for M. This enumerates every marked lattice once.
The simulated oracle works directly from W_N, with no subspace labels.
"""
from itertools import product
from collections import Counter


def experiment(p, n, depth, visit=None):
    modulus = p**depth
    zero = (0,)*n
    def add(x, y): return tuple((a+b)%modulus for a,b in zip(x,y))
    def scale(t, x): return tuple(t*a%modulus for a in x)
    def extend(H, x):
        out = set(H)
        v = x
        while v not in H:
            out.update(add(y, v) for y in H)
            v = add(v, x)
        return frozenset(out)
    def divisible(x): return all(a%p == 0 for a in x)
    ambient = frozenset(product(range(modulus),repeat=n))

    def all_lattices(W, j):
        if j > depth:
            yield W
            return
        base = frozenset(scale(p,x) for x in W)
        forbidden = frozenset(x for x in W if divisible(x))
        assert len(W) == len(base)*p**n
        todo = [base]
        seen = {base}
        # Representatives for W/pW up to scalar.
        lines = set()
        reps = []
        for x in sorted(W - forbidden):
            if x in lines: continue
            reps.append(x)
            lines.update(extend(base, x))
        while todo:
            H = todo.pop()
            yield from all_lattices(H, j+1)
            for x in reps:
                if x in H: continue
                K = extend(H, x)
                if K not in seen and K & forbidden == base:
                    seen.add(K)
                    todo.append(K)

    def solve(target):
        cache = {}
        def ask(x):
            assert not divisible(x)
            if x not in cache:
                cache[x] = max(j for j in range(depth+1)
                               if scale(p**(depth-j), x) in target)
            return cache[x]

        W = ambient
        active = [tuple(int(i==k) for i in range(n)) for k in range(n)]
        for j in range(1,depth+1):
            base = frozenset(scale(p,x) for x in W)
            forbidden = frozenset(x for x in W if divisible(x))
            lifts = []
            span = base
            for x in sorted(forbidden):
                if x not in span:
                    lifts.append(x)
                    span = extend(span, x)
            flag = len(lifts)
            assert len(active) == n-flag
            lifts += active

            U = base
            known = set(forbidden)
            active = []
            first = None
            # Traverse lines by last nonzero coordinate. Visit basis first.
            for k in range(flag, n):
                for digits in product(range(p), repeat=k):
                    x = lifts[k]
                    for a,y in zip(reversed(digits),lifts):
                        x = add(x,scale(a,y))
                    if x in known: continue
                    answer = ask(x)
                    known.update(extend(base,x))
                    if first is not None:
                        known.update(extend(extend(base,x),first))
                    if answer >= j:
                        if x not in U:
                            active.append(x)
                            U = extend(U, x)
                        if first is None:
                            first = x
                            known = {add(y,scale(i,x)) for i in range(p) for y in known}
                            known.update(extend(forbidden, first))
            assert known == W
            W = U
        assert W == target
        return len(cache)

    if visit is not None:
        for target in all_lattices(ambient,1):
            visit(target)
        return
    costs = Counter(solve(target) for target in all_lattices(ambient,1))
    fixed = (p**n - 1)//(p-1)*p**((depth-1)*(n-1))
    bound = (p**n - 1)//(p-1) + (depth-1)*(p**(n-1)-1)
    assert max(costs) == bound, (p,n,depth,costs,bound)
    print(f'p={p}, n={n}, N={depth}: {sum(costs.values())} lattices, '
          f'{fixed} fixed, {bound} adaptive, {costs[bound]} attain bound',flush=True)


if __name__ == '__main__':
    for example in ((2,1,4),(2,2,1),(2,2,2),(2,2,3),(2,2,4),(3,2,2),
                    (2,3,2),(3,3,1),(2,4,1),(2,4,2),(2,3,3)):
        experiment(*example)
