"""Finite tests of replacement, representation and positive realization.

Run with python3 scripts18.py. Standard library only, Python >=3.10.
A word is a tuple of (gift mask, demand mask). Rule costs and all checks
use integers. Constructed implementations have all prices scaled by 12.
"""
from itertools import combinations, permutations, product
from math import inf
from random import Random


def bits(mask):
    while mask:
        i = mask & -mask
        yield i
        mask ^= i


def subs(mask):
    a = mask
    while a:
        yield a
        a = (a - 1) & mask


def words(mask, initial=True):
    if initial:
        yield ()
    for a in list(subs(mask)) + ([0] if initial else []):
        for b in subs(mask ^ a):
            w = ((a, b),)
            yield w
            for part in words(mask ^ a ^ b, False):
                yield w + part


def price(rules, t):
    # Distinct masks with same size are incomparable in the proof order.
    states = {0: 0}
    for a, b in t:
        arrivals, states = states, {}
        for mask, p in arrivals.items():
            states[mask | a] = min(p, states.get(mask | a, inf))
        todo = list(states)
        for mask in todo:
            for x, y, c in rules:
                following = mask | y
                if x & ~mask or following == mask:
                    continue
                if states[mask] + c < states.get(following, inf):
                    states[following] = states[mask] + c
                    todo.append(following)
        states = {x: p for x,p in states.items() if not b & ~x}
    return min(states.values(), default=inf)


def serves(scripts, t):
    # Independently saturate released facts. Each output block depends
    # precisely on the cumulative earlier gifts of its own script.
    clauses = []
    for u in scripts:
        pre = 0
        for a, b in u:
            pre |= a
            clauses.append((pre, b))
    seen = 0
    for a, b in t:
        seen |= a
        for _ in range(len(clauses)):
            last = seen
            for body, head in clauses:
                if not body & ~seen:
                    seen |= head
            if seen == last:
                break
        if b & ~seen:
            return False
    return True


def insert(t, a, b):
    if not b:
        return t
    if a or not t:
        return t + ((a,b),)
    return t[:-1] + ((t[-1][0], t[-1][1] | b),)


def convert(t, j, prior, gift):
    a, b = t[j]
    after = b ^ (prior | gift)
    out = insert(t[:j], a, prior)
    x = gift if prior else (a | gift)
    if after:
        out = insert(out, x, after)
        x = 0
    for gift, demand in t[j+1:]:
        out = insert(out, x | gift, demand)
        x = 0
    return out


def ordering(t, costs):
    result = []
    for j, (_, b) in enumerate(t):
        orders = [p for p in permutations(bits(b))
                  if all(costs[convert(t,j,sum(p[:i]),x)] < costs[t]
                         for i, x in enumerate(p))]
        remain, order = b, ()
        while remain:
            for x in bits(remain):
                if costs[convert(t,j,remain ^ x,x)] < costs[t]:
                    order = (x,) + order
                    remain ^= x
                    break
            else:
                break
        assert bool(orders) == (not remain), (t, j)
        if remain:
            return None
        assert order in orders
        result.append(order)
    return result


def realize(prim, costs, k, n):
    rules, private = [], 1 << n
    for t in prim:
        c, pre = costs[t] * 12, 0
        if k == 1:
            order = ordering(t, costs)
            if not order:
                return None
            count = sum(map(len, order))
            token, private = private, private << 1
            rules.append((t[0][0], token, c - count))
            pre = token
            for (a,_), block in zip(t,order):
                pre |= a
                for x in block:
                    rules.append((pre,x,1))
                    pre |= x
        else:
            a, b = t[-1]
            ending = next((L for L in subs(b)
                           if L.bit_count() <= k and
                           costs[insert(t[:-1],a,b ^ L)] < costs[t]), 0)
            if not ending:
                return None
            out = [(g,y) for g,d in t[:-1] for y in bits(d)]
            out += [(a,y) for y in bits(b ^ ending)] + [(a,ending)]
            prev = 0
            for j,(g,y) in enumerate(out):
                pre |= g
                nxt = private if j < len(out)-1 else 0
                private <<= 1
                rules.append((pre | prev,y | nxt,1 if j else c - len(out) + 1))
                prev = nxt
    assert all(y.bit_count() <= k and p>0 for _,y,p in rules)
    return rules


class Tests:
    def __init__(self, n):
        self.n = n
        self.words = list(words((1 << n)-1))
        assert len(set(self.words)) == len(self.words)
        self.pairs = {t:[(u,v) for u in self.words for v in self.words
                         if serves([u,v],t)] for t in self.words}
        self.ones = {t:[u for u in self.words if serves([u],t)] for t in self.words}
        self.count = [0,0,0,0]

    def union(self, C, D):
        return {t:min(C[u]+D[v] for u,v in self.pairs[t]) for t in self.words}

    def primitive(self, C):
        return [t for t,c in C.items() if 0<c<inf
                and not any(u!=t and C[u]==c for u in self.ones[t])
                and not any(u and v and C[u]+C[v]==c for u,v in self.pairs[t])]

    def from_rules(self, R):
        return {t:price(R,t) for t in self.words}

    def from_scripts(self, script_prices):
        out = dict.fromkeys(self.words, inf)
        keys = list(script_prices)
        for r in range(min(len(keys), self.n)+1):
            for us in combinations(keys, r):
                cost = sum(script_prices[u] for u in us)
                for t in self.words:
                    if cost < out[t] and serves(us,t):
                        out[t] = cost
        return out

    def check(self, C, heads=None):
        assert self.union(C,C) == C
        prim = self.primitive(C)
        assert self.from_scripts({u:C[u] for u in prim}) == C
        assert all(self.from_scripts({u:C[u] for u in prim if u!=t})[t] > C[t]
                   for t in prim)
        self.count[0] += 1
        for k in range(1,4):
            R = realize(prim,C,k,self.n)
            if R is not None:
                assert self.from_rules(R) == {t:c*12 for t,c in C.items()}
                self.count[k] += 1
            elif heads is not None:
                assert k < heads
        return prim


def elementary():
    A = Tests(3)
    # u=1, v=2, z=4, private t=8.
    R = [(0,8,1),(8,1,1),(4|8,2,1),(4,1,1)]
    S = [(0,1,2),(4,1,1),(4,2,2)]
    C, D = A.from_rules(R), A.from_rules(S)
    assert all(C[t]==D[t] for t in A.words if len(t)<=1)
    w = ((0,1),(4,2))
    assert (C[w],D[w]) == (3,4)
    assert w in A.check(C,1) and w not in A.check(D,1)
    E = [(1,4,1)]
    assert (price(R+E,((0,2),)),price(S+E,((0,2),))) == (4,5)
    assert A.union(C,A.from_rules(E)) == A.from_rules(R+E)
    # Static unary realization versus contextual unary realization.
    Q = [(0,x,2) for x in [1,2,4]] + [(0,3,3),(0,7,4),(1,6,3),(2,5,3)]
    C = A.from_rules(Q)
    for t in A.words:
        if len(t)==1:
            a,b = t[0]
            assert all(price(Q,((a|x,b),)) < C[t] for x in bits(b))
            assert any(price(Q,((a,b^x),)) < C[t] for x in bits(b))
    t = ((0,7),)
    assert t in A.check(C,3) and not ordering(t,C)
    print("Opening pair and static/contextual unary distinction verified.")
    return A


def exhaustive():
    A = Tests(2)
    universe = [(x,y,1) for y in bits(7) for x in [0]+list(subs(7 ^ y))]
    reps = {}
    for flags in product([0,1],repeat=len(universe)):
        R = [r for r,b in zip(universe,flags) if b]
        C = A.from_rules(R)
        key = tuple(C.items())
        if key not in reps:
            A.check(C,1)
            reps[key] = R
    for key,R in reps.items():
        for key2,S in reps.items():
            rename = lambda x: (x&3) | ((x&4)<<1)
            T = R + [(rename(a),rename(b),c) for a,b,c in S]
            assert A.from_rules(T) == A.union(dict(key),dict(key2))
    print(f"{1<<len(universe)} unary unit systems, two visible facts + one private, "
          f"{len(reps)} tables and {len(reps)**2} ordered compositions verified.")


def sample(A):
    rng = Random(314159)
    for _ in range(200):
        catalog = {u:rng.randrange(1,7) for u in rng.sample(A.words[1:],4)}
        A.check(A.from_scripts(catalog))
    for _ in range(100):
        R = []
        for j in range(2):
            bound = rng.choice([1,2,3])
            rules = []
            for i in range(6):
                available = 7 | (8 << j)
                b = rng.choice([b for b in subs(available) if b.bit_count()<=bound])
                a = rng.choice([0]+list(subs(available ^ b)))
                rules.append((a,b,rng.randrange(1,7)))
            A.check(A.from_rules(rules), bound)
            R.append(rules)
        assert A.from_rules(R[0]+R[1]) == A.union(*map(A.from_rules,R))
    n,a,b,c = A.count
    print(f"{n} three-fact tables, {len(A.words)} words each including empty, "
          f"all primitive presentations tested. Positive realizations checked "
          f"by bound 1,2,3 = {a},{b},{c}. Also 100 disjoint-private compositions.")


if __name__ == "__main__":
    A = elementary()
    exhaustive()
    sample(A)
