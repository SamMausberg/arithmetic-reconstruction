"""Finite checks for the two interval tests. All comparisons use integers.

Lattice elements are actual subgroups, not coordinate labels. Matroid
families are enumerated by the basis exchange axiom. The actual choices
are selected by maximizing over bases, independently of any prefix rule.
Run without -O. This is a test, not part of either general proof.
"""
from functools import cache
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Run without Python optimization.")


def lattice(name, add):
    """All subgroups of the given abelian group of order eight."""
    M, zero = frozenset(range(8)), frozenset({0})

    @cache
    def join(A, B):
        return frozenset(add(a, b) for a in A for b in B)

    def rk(A):
        assert len(A) in (1, 2, 4, 8)
        return len(A).bit_length() - 1

    def miss(A, K):
        return rk(A) - rk(A & K)

    members = []
    for bits in range(1, 256, 2):
        A = frozenset(i for i in M if bits >> i & 1)
        if join(A, A) == A:
            members.append(A)
    assert len(members) == (16 if name == "C2^3" else 8)

    def step(A, K):
        return tuple(join(S & K, R) for S, R in zip(A, (zero,)+A)) + (M,)

    def degrees(A, lo=zero, hi=M):
        before, out = rk(lo), []
        for d, S in enumerate(A):
            now = rk(join(S & hi, lo))
            out.extend([d]*(now-before))
            before = now
        assert len(out) == rk(hi) - rk(lo)
        return out

    # All chains containing the endpoints, including nonsplit intervals.
    chains = [(zero, M)] + [(zero, U, M) for U in members if zero < U < M]
    chains.extend((zero, U, V, M) for U in members for V in members if zero < U < V < M)
    cuts = 0
    for chain in chains:
        old = chain[1:]
        for K in members:
            new = step(old, K)
            for d, U in enumerate(new):
                j = rk(U)
                assert all(S <= U or U <= S for S in old)
                assert sum(degrees(new)[:j])-sum(degrees(old)[:j]) == miss(U, K)
                cuts += 1

    # Every three-day stream. Pick each possible one-step internal cut
    # and the five constant rates. Multiply all rates by four.
    targets = [((zero, M), (i,)) for i in range(5)]
    targets.extend(((zero, U, M), (1, 3)) for U in members if zero < U < M)
    for P in chains:
        if len(P) == 4:
            targets.append((P, (0, 2, 4)))
    streamcases = 0
    for P, rates in targets:
        h = {U: sum(v*(rk(U & Y)-rk(U & X)) for v, X, Y in zip(rates, P, P[1:]))
             for U in members}
        for word in product(members, repeat=3):
            B = {U: [0] for U in members}
            A, D = (M,), 0
            for t, K in enumerate(word, 1):
                A = step(A, K)
                for U, values in B.items():
                    b = values[-1]+4*miss(U, K)-h[U]
                    D = max(D, max(values)-b, b if U in P else 0)
                    values.append(b)
                for v, lo, hi in zip(rates, P, P[1:]):
                    assert all(abs(4*a - t*v) <= 4*D for a in degrees(A, lo, hi))
            streamcases += 1

    # All ordered lists of lengths 1 through 4, then a reversed second pass.
    # Compute the lower convex envelope by all chords through two distinct ranks.
    passes = 0
    for k in range(1, 5):
        for word in product(members, repeat=k):
            costs = [min(sum(miss(U, K) for K in word)
                         for U in members if rk(U) == j) for j in range(4)]
            S = [min(6*((b-j)*costs[a]+(j-a)*costs[b])//(b-a)
                     for a, b in combinations(range(4), 2) if a <= j <= b)
                 for j in range(4)]
            A = (M,)
            for r, order in enumerate((word, reversed(word)), 1):
                for K in order:
                    A = step(A, K)
                a = degrees(A)
                for j in range(4):
                    assert 0 <= k*(r*S[j]-6*sum(a[:j])) <= 6*(k*k//4)*j*(3-j)
                passes += 1
    print(name, "cuts", cuts, "streams with targets", streamcases, "pass ends", passes)


def families(n):
    for r in range(n+1):
        layer = [s for s in range(1 << n) if s.bit_count() == r]
        for mask in range(1, 1 << len(layer)):
            yield frozenset(x for j, x in enumerate(layer) if mask >> j & 1)


def bad_exchange(F, n):
    for A in F:
        for B in F:
            for a in range(n):
                if (A & ~B) >> a & 1:
                    C, W = A ^ (1 << a), B & ~A
                    if all(C | (1 << b) not in F for b in range(n) if W >> b & 1):
                        return C, W
    return None


def rank(F, s):
    return max((s & A).bit_count() for A in F)


def witnesses():
    good = bad = 0
    for n in range(1, 6):
        full = (1 << n)-1
        for F in families(n):
            violation = bad_exchange(F, n)
            if violation is None:
                good += 1
                continue
            C, W = violation
            forced = full ^ (C | W)
            nodes = [1 << v for v in range(n) if W >> v & 1]
            edges = [a | b for a, b in zip(nodes, nodes[1:])]
            for S in range(full+1):
                capacity = rank(F, S) + (S & forced).bit_count() + sum(bool(e & S) for e in edges)
                assert capacity >= S.bit_count()
            assert all((C & ~A).bit_count()+(forced & A).bit_count() >= 1 for A in F)
            bad += 1
    assert good == 2+5+16+68+406
    print("nonempty equicardinal families through five elements:", good, "matroid,", bad, "obstructed")


def trajectories():
    n = 3
    sets = list(range(1 << n))
    allset = sets[-1]
    mats = [F for F in families(n) if bad_exchange(F, n) is None]

    @cache
    def subsums(x):
        return tuple(sum(x[i] for i in range(n) if S >> i & 1) for S in sets)

    @cache
    def choose(F, w):
        vals = subsums(w)
        m = max(vals[A] for A in F)
        return tuple(A for A in F if vals[A] == m)

    def next_load(L, basis):
        return tuple(v+2*(basis >> i & 1) for i, v in enumerate(L))

    # x, L, B, errors and D are in half-units.
    tasks = []
    for F in mats:
        for x in product(range(3), repeat=n):
            b = tuple(2*rank(F, S)-subsums(x)[S] for S in sets)
            tasks.append((F, x, b))
    moving = fixed = 0
    for F, x, b in tasks:
        for G, y, c in tasks:
            BC = tuple(a+d for a, d in zip(b, c))
            D = max(0, -min(b), -min(c), -min(BC), b[allset], BC[allset])
            total = tuple(a+d for a, d in zip(x, y))
            q = tuple(min(0, a, d) for a, d in zip(BC, c))
            for A in choose(F, x):
                L = next_load((0,)*n, A)
                w = tuple(a-d for a, d in zip(total, L))
                for B in choose(G, w):
                    z = tuple(a-d for a, d in zip(total, next_load(L, B)))
                    assert max(map(abs, z)) <= (n+1)*D+n-1
                    for S, val in enumerate(subsums(z)):
                        j = S.bit_count()
                        assert val + q[S] <= (D+1)*j*(n-j)
                    moving += 1
            if x == y:
                for v in set(x):
                    P = sum(1 << i for i in range(n) if x[i] <= v)
                    D = max(D, b[P], BC[P])
                for A in F:
                    L = next_load((0,)*n, A)
                    for B in choose(G, tuple(-v for v in L)):
                        z = tuple(a-d for a, d in zip(total, next_load(L, B)))
                        assert max(map(abs, z)) <= (n+1)*D+n-1
                        fixed += 1
    print("two-day trajectories on three elements:", moving, "deficit,", fixed, "least-loaded")


if __name__ == "__main__":
    lattice("C2^3", lambda a, b: a ^ b)
    lattice("C4 x C2", lambda a, b: (a+b) % 4 + ((a ^ b) & 4))
    witnesses()
    trajectories()
