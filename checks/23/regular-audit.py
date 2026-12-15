#!/usr/bin/env python3
"""Independent finite checks of the regular-language calculation.

The program uses only the standard library. No assertion here supplies a
proof for arbitrary automata. Run with assertions enabled.
"""
from collections import Counter

from functools import lru_cache
from itertools import permutations, product

import random

stats = Counter()
primes = (2, 3, 5, 7)
randomizer = random.Random(20261214)


@lru_cache(None)
def mul(x, y):
    return tuple(y[i] for i in x)


def times(*args):
    x = args[0]
    for y in args[1:]:
        x = mul(x, y)
    return x


def generated(e, gens):
    result = {e}
    todo = list(result)
    while todo:
        x = todo.pop()
        for y in gens:
            a = mul(x, y)
            if a not in result:
                result.add(a)
                todo.append(a)
    return frozenset(result)


def group_data(e, G):
    inv = {x: next(y for y in G if mul(x, y) == e) for x in G}
    orders = {}
    for x in G:
        assert mul(inv[x], x) == e
        y = x
        for j in range(1, len(G) + 1):
            if y == e:
                orders[x] = j
                break
            y = mul(y, x)
        assert x in orders
    gp = generated(e, {times(inv[x], inv[y], x, y) for x in G for y in G})
    return inv, orders, gp


def p_core(e, G, orders, p):
    K = generated(e, {x for x in G if orders[x] % p})
    size = len(G) // len(K)
    while size % p == 0:
        size //= p
    assert size == 1
    return K


def permutation(*v):
    return tuple(x - 1 for x in v)


def group_examples():
    groups = {
        'D8': ((1, 2, 3, 0), (0, 3, 2, 1)),
        'S3': ((1, 2, 0), (1, 0, 2)),
        'A4': ((1, 2, 0, 3), (0, 2, 3, 1)),
        'S4': ((1, 2, 3, 0), (1, 0, 2, 3)),
        'A5': (permutation(2, 3, 1, 4, 5), permutation(2, 3, 4, 5, 1)),
    }
    expected = {
        'D8': (8, 2, 1, 2, 2, 2), 'S3': (6, 3, 3, 1, 3, 3),
        'A4': (12, 4, 1, 4, 4, 4), 'S4': (24, 12, 12, 4, 12, 12),
        'A5': (60, 60, 60, 60, 60, 60)
    }
    for name, generators in groups.items():
        e = tuple(range(len(generators[0])))
        G = generated(e, generators)
        inv, orders, H = group_data(e, G)
        N = [p_core(e, H, orders, p) for p in primes]
        sizes = (len(G), len(H)) + tuple(map(len, N))
        assert sizes == expected[name]
        for subgroup in N:
            for x in G:
                assert all(times(inv[x], a, x) in subgroup for a in subgroup)
        G = sorted(G)
        if name == 'A5':
            T = {e}
            for b in range(1, 300):
                T = {mul(x, y) for x in T for y in generators}
                if len(T) == 60:
                    print("A5 first full binary block length", b)
                    break
            assert len(T) == 60
        print(name, "|G|, |G'|, |N_2|, |N_3|, |N_5|, |N_7|", sizes)
        # Track the exact original suffix product against the exposed
        # state and the sum over exponents retained by the backward scan.
        for _ in range(500):
            gamma = randomizer.choice([x for x in H if x != e])
            q = orders[gamma]
            powers = [e]
            for i in range(1, q):
                powers.append(mul(powers[-1], gamma))
            tail = T = e
            pending = 0
            for _ in range(50):
                B, D = randomizer.choices(G, k=2)
                z = randomizer.randrange(q)
                V = times(B, D, T)
                tail = times(powers[z], B, D, tail)
                if V == e:
                    pending = (pending + z) % q
                    T = e
                    stats['reserved exponents'] += 1
                else:
                    T = mul(powers[z], V)
                assert tail == mul(T, powers[pending])
                stats['backward scan identities'] += 1


def kernels(S):
    r = min(len(set(s)) for s in S)
    I = frozenset(s for s in S if len(set(s)) == r)
    es = sorted(s for s in I if mul(s, s) == s)
    return I, es


def coordinates(P, b, e):
    S = set(P[b])
    assert S == set(P[2*b])
    I, es = kernels(S)
    assert e in es
    f = {x: times(e, x, e) for x in S}
    G = set(f.values())
    inv, orders, gp = group_data(e, G)
    ij = {s: (times(s, e, inv[f[s]]), times(inv[f[s]], e, s)) for s in I}
    L, R = ({v[j] for v in ij.values()} for j in (0, 1))
    assert len(I) == len(L) * len(G) * len(R)
    for i, g, j in product(L, G, R):
        s = times(i, g, j)
        assert ij[s] == (i,j) and f[s] == g
    for s, (i, j) in ij.items():
        for x in S:
            assert ij[mul(s, x)][0] == i
            assert ij[mul(x, s)][1] == j
    gens = {mul(j,i) for j in R for i in L} | gp
    before = generated(e, gens)
    if len(before) != len(G):
        for t in range(1, b):
            X, Y = tuple(P[t]), tuple(P[b-t])
            x0, y0 = X[0], Y[0]
            # Fixing both baselines suffices modulo commutators. Check
            # the other baselines independently below for small sets.
            for x, y in product(X, Y):
                gens.add(times(inv[f[mul(x0, y)]], f[mul(x, y)],
                               inv[f[mul(x, y0)]], f[mul(x0, y0)]))
    H = generated(e, gens)
    if len(H) > len(before):
        stats['mixed generators needed'] += 1
    if len(before) > len(gp):
        stats['sandwich generators needed'] += 1
    if len(H) != len(G):
        for a in S:
            for c in S:
                assert times(inv[f[mul(a,c)]], f[a], f[c]) in H
        if b <= 15 and len(S) <= 12:
            for t in range(1,b):
                X,Y = tuple(P[t]), tuple(P[b-t])
                for x,x0,y,y0 in product(X,X,Y,Y):
                    assert times(inv[f[mul(x0,y)]], f[mul(x,y)],
                                 inv[f[mul(x,y0)]], f[mul(x0,y0)]) in H
                    stats['all-baseline mixed checks'] += 1
    Ns = [H] + [p_core(e, H, orders, p) for p in primes]
    Ks = [p_core(e, G, orders, p) for p in primes]
    for subgroup in Ns + Ks:
        for g in G:
            assert all(times(inv[g],s,g) in subgroup for s in subgroup)
    for N, K in zip(Ns[1:], Ks):
        assert N <= H and N <= K
    # Compare the invariant partitions themselves, prior to choosing
    # start state or accepting set. This tests every such choice together.
    partitions = []
    for U in Ns + Ks:
        seen = set()
        labels = set()
        for x in I:
            if x in seen:
                continue
            i,j = ij[x]
            fibre = frozenset(times(i, f[x], h, j) for h in U)
            assert not seen.intersection(fibre)
            seen.update(fibre)
            labels.add(fibre)
        assert seen == I
        partitions.append(frozenset(labels))
    return tuple(partitions)


def powers(pair):
    ident = tuple(range(len(pair[0])))
    P = [Counter({ident:1})]
    def through(t):
        while len(P)<=t:
            counts = Counter()
            for x,w in P[-1].items():
                for y in pair:
                    counts[mul(x,y)] += w
            P.append(counts)
    for b in range(1,501):
        through(2*b)
        if P[b].keys() == P[2*b].keys():
            through(4*b)
            return P,b
    raise AssertionError(pair)


def graph(pair):
    P,b = powers(pair)
    S = set(P[b])
    I, es = kernels(S)
    assert es and all(mul(a,c) in S for a in S for c in S)
    stats['automata up to relabeling and swapping letters'] += 1
    stats['labelled automata represented'] += len(orbit(pair))
    stats['largest chosen b'] = max(stats['largest chosen b'], b)
    base = None
    for e in es:
        for bb in [b,2*b]:
            partitions = coordinates(P,bb,e)
            if base is None:
                base = partitions
            else:
                assert base == partitions
            stats['basis/block checks'] += 1
    return base


def orbit(pair):
    out = set()
    for pi in permutations(range(len(pair[0]))):
        inverse = tuple(pi.index(x) for x in range(len(pi)))
        a,b = (times(pi,x,inverse) for x in pair)
        out.add((a,b))
        out.add((b,a))
    return out


def all_graphs():
    for d in range(1,5):
        alphabet = tuple(product(range(d), repeat=d))
        seen = set()
        for pair in product(alphabet,repeat=2):
            if pair in seen:
                continue
            seen.update(orbit(pair))
            graph(pair)
        assert len(seen) == d**(2*d)
        print("Checked all",d**(2*d),"ordered binary actions on",d,"states", flush=True)
    # A pair-contribution automaton has two parity states and four pending
    # states. These test mixed generators absent in smaller automata.
    for q in (2,3,4,6):
        pair = []
        for bit in (0,1):
            x = tuple(q+2*a+bit for a in range(q))
            x += tuple((a+prev*bit)%q for a in range(q) for prev in (0,1))
            pair.append(x)
        P,b = powers(tuple(pair))
        I,es = kernels(set(P[b]))
        parts = coordinates(P,b,es[0])
        # Both possible pair alignments act on the full state set.
        # The initial state sees only the first alignment.
        assert {len(fibre) for fibre in parts[0]} == {q*q}
        assert {len({s[0] for s in fibre}) for fibre in parts[0]} == {q}
        for j,p in enumerate(primes):
            u = q
            while u % p == 0:
                u //= p
            assert {len(fibre) for fibre in parts[j+1]} == {u*u}
            assert {len({s[0] for s in fibre}) for fibre in parts[j+1]} == {u}
        print("Pair counter", q, "block", b, "ideal", len(I), "block-fibre sizes",
              [len(next(iter(part))) for part in parts[:5]],flush=True)


def cyclic_examples():
    for q in range(2, 16):
        for x,y,d in product(range(q), repeat=3):
            A = set(range(2*q*x,2*q*x+q))
            B = set()
            for u in range(q):
                r = (u*y+d)%q
                B.update(range(2*q*u,2*q*u+r))
                B.update(range(2*q*u+q,2*q*(u+1)-r))
            assert (len(A),len(B),len(A&B)) == (q,q*q,(x*y+d)%q)
            stats['slot counts'] += 1
    for q in range(2, 13):
        for m in (2,3,4,5,6,10,12,15,30):
            factors = [p for p in primes if m%p==0]
            mods = []
            for p in factors:
                t = 1
                while q%(t*p)==0:
                    t *= p
                mods.append(t)
            for mask in range(1<<q):
                A = {i for i in range(q) if mask>>i & 1}
                projections = [{a%t for a in A} for t in mods]
                star = {x for x in range(q)
                        if all(x%t in proj for t,proj in zip(mods,projections))}
                assert A <= star
                via_gate = {x for x in range(q)
                            if sum(m//p * (x%t not in proj)
                                   for p,t,proj in zip(factors,mods,projections))%m == 0}
                assert star == via_gate
                if (q,m,A) == (6,6,{0,1}):
                    assert star == {0,1,3,4}
                stats['cyclic CRT closures'] += 1
    for q in range(2, 6):
        for l in range(2,8):
            points = tuple(product(range(q),repeat=l))
            for D in range((l-1)//2+1):
                near = set()
                for u in points:
                    if u.count(0)<=max(u.count(j) for j in range(1,q))+2*D:
                        continue
                    near.add(u)
                for _ in range(D):
                    near = {u[:a]+(i,)+u[a+1:] for u in near for i in range(q) for a in range(l)}
                assert all(u.count(0)>max(u.count(j) for j in range(1,q)) for u in near)
                assert len({tuple((x-u[-1])%q for x in u[:-1]) for u in near}) == len(near)
                stats['frequency neighbourhoods'] += 1


if __name__ == "__main__":
    group_examples()
    all_graphs()
    cyclic_examples()
    print("Independent regular-language finite checks passed")
    for k,v in sorted(stats.items()):
        print(k,v)
