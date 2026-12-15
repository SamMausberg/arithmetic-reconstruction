#!/usr/bin/env python3
"""Finite checks for How much independence does a sunflower need?

Run with Python 3.10 or later, assertions enabled. Uses exact rationals
and integer bit masks for sets. These examples test identities in the
proof, not the large asymptotic hypotheses of its corollaries.
"""
from fractions import Fraction as Q
from collections import defaultdict
from math import prod, comb
from itertools import combinations, permutations, product

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def subsets(m):
    j = m
    while j:
        yield j
        j = (j - 1) & m
    yield 0


def inside(a, b):
    return a & ~b == 0


def bits(a):
    return (1 << i for i in range(a.bit_length()) if (a >> i) & 1)


def spread(mu, n, R):
    assert sum(mu.values()) <= 1
    assert all(v >= 0 for v in mu.values())
    for U in range(1 << n):
        assert sum(m for M, m in mu.items() if inside(U, M)) <= Q(1, R ** U.bit_count())


def weight(mu, V, p):
    return sum(m / p ** M.bit_count() for M, m in mu.items() if inside(M, V))


def prob(V, n, p):
    return p ** V.bit_count() * (1 - p) ** (n - V.bit_count())


def raw_character(A, Y, d):
    return prod((d - 1) if i & Y else -1 for i in bits(A))


def test_bias(n, d, sign, family, R):
    """Use (n−1)-wise independent inputs of marginal q = 1/d.

    A signed top parity perturbation cancels on every proper marginal.
    Work with unnormalized characters, so no square roots occur.
    """
    assert sign in (1, -1)
    q, p, e = Q(1, d), Q(1, 4*d), 4*d
    ell, w = (n-1)//2, max(map(int.bit_count, family))
    mu = dict.fromkeys(family, Q(1, len(family)))
    spread(mu, n, R)
    cube = range(1 << n)
    law = {Y: prob(Y, n, q) + Q(sign*(-1)**Y.bit_count(), d**n) for Y in cube}
    assert min(law.values()) >= 0 and sum(law.values()) == 1
    for A in cube:
        if 0 < A.bit_count() < n:
            assert sum(law[Y]*raw_character(A, Y, d) for Y in cube) == 0
    T = [Y for Y in cube if not any(inside(M,Y) for M in family)]
    alpha = sum(law[Y] for Y in T)
    c = {A:sum(law[Y]*raw_character(A,Y,d) for Y in T)
         for A in cube if A.bit_count() <= ell}
    assert sum(z*z / (d-1)**A.bit_count() for A,z in c.items()) <= alpha
    energy = Q()
    for M in family:
        projected = defaultdict(Q)
        for A, z in c.items():
            projected[A & ~M] += z
        assert all(z == 0 for B,z in projected.items() if B.bit_count() <= ell-w)
        energy += mu[M] * sum(z*z / (e-1)**B.bit_count() for B,z in projected.items())
    G = {Y:sum(c[A] * raw_character(A,Y,e) / (e-1)**A.bit_count() for A in c)
         for Y in cube}
    assert sum(prob(Y,n,p)*G[Y] for Y in cube) == alpha
    assert sum(prob(Y,n,p)*G[Y]**2 for Y in cube) <= alpha
    assert sum(prob(Y,n,p)*G[Y]**2*weight(mu,Y,p) for Y in cube) == energy
    rho2 = Q(d-1,e-1)
    eta = rho2 * (1+1/(p*R))
    assert eta <= 1
    assert energy <= 2**w * eta**(ell-w+1) * alpha
    # Verify the projection used in the unweighted union bound.
    for M in family:
        for Y in cube:
            if inside(M,Y):
                assert G[Y] == sum(c[A] * raw_character(A,Y,e) / (e-1)**A.bit_count()
                                    for A in c if (A & ~M).bit_count() > ell-w)
    return alpha


def test_posterior(n, mu, s, R, p, b, tau):
    """One trial on all V, including cases with appreciable losses.

    Check the retained law, both expected-loss bounds and the
    telescoping inequality on all sets B. Returns the actual mean loss.
    """
    spread(mu, n, R)
    assert b <= p and p*R >= 1
    cube = range(1 << n)
    H = [weight(mu, U, b) for U in cube]
    low, long = Q(), Q()
    for V in cube:
        nxt = defaultdict(Q)
        mass_low, mass_long = Q(), Q()
        for E, mass in mu.items():
            U = V | E
            if H[U] < tau:
                mass_low += mass
                continue
            for F, value in mu.items():
                if not inside(F, U):
                    continue
                a = mass * value / (b**F.bit_count() * H[U])
                G = F & ~V
                assert inside(G, E)
                if G.bit_count() > s//2:
                    mass_long += a
                else:
                    nxt[G] += a
        assert sum(nxt.values())+mass_low+mass_long == sum(mu.values())
        spread(nxt, n, R)
        low += prob(V,n,b) * mass_low
        long += prob(V,n,b) * mass_long
        for B in cube:
            assert weight(nxt,B,p) <= (p/b)**s / tau * weight(mu,B|V,p)
    assert low == sum(prob(U,n,b)*H[U] for U in cube if H[U] < tau) <= tau
    assert long <= sum(comb(s,j)/(b*R)**j for j in range(s//2+1,s+1)) / tau
    return low + long


def test_substitution(n, family, D, R):
    """Run the local-mixture method, including its signed cancellations."""
    mu = dict.fromkeys(family, Q(1,len(family)))
    spread(mu,n,R)
    w = max(map(int.bit_count,family))
    assert D-1 <= Q(R,2)
    c = defaultdict(Q)
    c[0] = 1
    for a in range(D):
        for A in [A for A in c if A.bit_count() == a]:
            h = c.pop(A)
            valid = [M for M in mu if not (A & M)]
            assert 2*len(valid) >= len(mu)
            for M in valid:
                for B in subsets(M):
                    if B:
                        c[A|B] -= Q(h,len(valid))
    assert all(D <= A.bit_count() <= D+w-1 for A in c)
    for Y in range(1 << n):
        if not any(inside(M,Y) for M in mu):
            for d in (2, 3, 7):
                assert sum(z*raw_character(A,Y,d) for A,z in c.items()) == 1
        for a in range(D,D+w):
            mass = sum(abs(z) for A,z in c.items() if A.bit_count()==a and inside(Y,A))
            assert mass <= (3*w)**a * Q(D,R*w)**Y.bit_count()
    return len(c)


def rank(rows):
    rows = list(rows)
    r = 0
    while any(rows):
        pivot = max(rows)
        rows = [min(a, a ^ pivot) for a in rows]
        r += 1
    return r


def determinant_minor(rows, I, J):
    return sum(all(rows[i] & (1 << j) for i,j in zip(I,P)) for P in permutations(J)) % 2


def test_rank():
    # Characteristic two is especially sensitive to cancellation.
    total = 0
    for m,n in [(2,4),(3,3),(4,2)]:
        for rows in product(range(1 << n), repeat=m):
            r = rank(rows)
            units = [sum(I)+sum(J) for I in combinations(range(m),r)
                     for J in combinations(range(n),r) if determinant_minor(rows,I,J)]
            assert units.count(min(units)) == 1
            total += 1
    return total


def test_side_remark():
    # A projection retaining all degrees >ell-w would be wrong.
    # For w=ell=1, q=1/2, p=1/8 and M={1}, G(1)=0 but its tail is -1/2.
    const = Q(1,2)
    tail = -Q(1,2)*raw_character(1,1,8)/7
    assert const+tail == 0 != tail



def test_first(q, h, d):
    """Enumerate every affine map, allowing unlabelled inputs.

    The tests are the h coordinate polynomials followed by a constant.
    The first-hit matrix of a slice has rank at most d+1.
    """
    points = list(product(range(q), repeat=h))
    domain = list(product(range(q), repeat=d))
    first = {y: next((i for i,x in enumerate(y) if x), h) for y in points}
    # Remove a nonempty subset of successful inputs with a fixed rule.
    first = {y:i for y,i in first.items() if sum(y)%q != q-1}
    p = [Q(sum(i==j for j in first.values()),len(points)) for i in range(h+1)]
    N, H = q**d, d+1
    Z1, Z2, seen = [[0]*(h+1) for _ in range(3)]
    total = 0
    for A in product(points, repeat=d+1):
        Z = [0]*(h+1)
        for x in domain:
            y = tuple((A[0][j]+sum(a*v[j] for a,v in zip(x,A[1:])))%q
                      for j in range(h))
            if y in first:
                Z[first[y]] += 1
        assert sum(v>0 for v in Z) <= H
        for i,v in enumerate(Z):
            Z1[i] += v
            Z2[i] += v*v
            seen[i] += v>0
        total += 1
    for i,r in enumerate(p):
        assert Z1[i] == total*N*r
        assert Z2[i] == total*N*r*(1+(N-1)*r)
        assert seen[i] >= total*N*r/(1+(N-1)*r)
    assert sum(N*r/(1+(N-1)*r) for r in p) <= H
    assert sum(r*(1-Q(seen[i],total)) for i,r in enumerate(p)) <= Q(H,N)
    return total


def test_toeplitz(q, b, r):
    """All diagonal strings, all nonzero differences, all target sums."""
    diffs = [z for z in product(range(q),repeat=b) if any(z)]
    targets = list(product(range(q),repeat=r))
    hist = {z:dict.fromkeys(targets,0) for z in diffs}
    subsets = [z for z in diffs if max(z)==1 and sum(z)==2]
    counts = [0]*len(subsets)
    pairs = list(combinations(range(len(subsets)),2))
    joint = dict.fromkeys(pairs,0)
    total = 0
    for key in product(range(q),repeat=b+r-1):
        sums = {}
        for z in diffs:
            y = tuple(sum(v*key[b-1+i-j] for j,v in enumerate(z))%q for i in range(r))
            hist[z][y] += 1
            sums[z] = y
        for v in targets:
            ok = [sums[z]==v for z in subsets]
            for i,hit in enumerate(ok):
                counts[i] += hit
            for i,j in pairs:
                joint[i,j] += ok[i] and ok[j]
        total += len(targets)
    assert all(set(v.values())=={q**(b-1)} for v in hist.values())
    assert set(counts)=={total//q**r}
    assert set(joint.values())=={total//q**(2*r)}
    return len(diffs), len(pairs), total


def test_sample_split(n, x, b):
    """Every pair in the one-step product decomposition."""
    assert 0 < b < x < 1
    c = (x-b)/(1-b)
    got = [Q() for _ in range(1 << n)]
    for V,U in product(range(1 << n),repeat=2):
        got[V|U] += prob(V,n,b)*prob(U,n,c)
    assert all(got[Z]==prob(Z,n,x) for Z in range(1 << n))
    return len(got)


def test_trial_budgets():
    """Exact rational checks for the finite recursion at small widths."""
    total = 0
    for w,D in product(range(1,32),range(1,12)):
        L = D+(w-1).bit_length()
        u,v = Q(1,8*L),Q(1,8*(w+D))
        def B(s,m):
            return (s.bit_length()+m)*u+(2*s+m)*v
        def A(s):
            return Q(2048*(w+D),s+1)
        assert B(w,L+1)<=Q(7,8)
        assert 2*A(w)**(2*w)<=2**(24*(w+D))
        K = [Q(1)]
        for s in range(1,w+1):
            K.append(K[-1]/(1-Q(1,2**s)))
            assert K[s] <= 4
            assert K[s//2]+Q(1,2**s)*K[s] <= K[s]
            b = u+s*v
            assert A(s//2)**(2*(s//2))*(64/b)**s <= A(s)**(2*s)
            for m in range(L+2):
                assert B(s//2,m)+b <= B(s,m)
                if m >= s:
                    assert B(s,m-s)+b <= B(s,m)
                total += 1
    return total


def solve_square(rows, rhs):
    """Solve a nonsingular small system over Q, returning None if singular."""
    n = len(rows)
    A = [[Q(c) for c in row] + [Q(b)] for row, b in zip(rows, rhs)]
    for j in range(n):
        piv = next((i for i in range(j, n) if A[i][j]), None)
        if piv is None:
            return None
        A[j], A[piv] = A[piv], A[j]
        A[j] = [c / A[j][j] for c in A[j]]
        for i in range(n):
            if i != j and A[i][j]:
                t = A[i][j]
                A[i] = [u - t*v for u, v in zip(A[i], A[j])]
    return [a[-1] for a in A]


def local_probability(w, q, r):
    """Enumerate basic solutions of the one-block maximum problem."""
    moments = [comb(w, i) * q**i for i in range(r+1)]
    records = []
    for support in combinations(range(w+1), r+1):
        rows = [[comb(j, i) for j in support] for i in range(r+1)]
        weight = solve_square(rows, moments)
        assert weight is not None
        if min(weight) >= 0:
            records.append(weight[-1] if w in support else Q(0))
    return max(records), min(records)


def block_optimum(w, q, r):
    """Independently solve (3.4) by enumerating vertices for k >= w."""
    pi = [comb(w, j) * q**j * (1-q)**(w-j) for j in range(w+1)]
    c = [[comb(j, i) - comb(w, i)*q**i for j in range(w)] for i in range(1, r+1)]
    best = Q(-1)
    answer = None
    for free in combinations(range(w), r):
        fixed = [j for j in range(w) if j not in free]
        rows = [[row[j] for j in free] for row in c]
        for bits_at_bounds in product((0, 1), repeat=len(fixed)):
            sigma = [Q(0) for j in range(w+1)]
            for b, j in zip(bits_at_bounds, fixed):
                sigma[j] = pi[j] * b
            rhs = [-sum(row[j]*sigma[j] for j in fixed) for row in c]
            x = solve_square(rows, rhs)
            if x is None or any(not 0 <= a <= pi[j] for a, j in zip(x, free)):
                continue
            for j, a in zip(free, x):
                sigma[j] = a
            if sum(sigma) > best:
                best, answer = sum(sigma), sigma
    assert answer is not None and 0 <= best < 1
    return best, answer, pi


def test_dual(w, q, r, pi, B, M):
    """Check the dual by normalizing products with r zeros on integer levels."""
    candidates = []
    majorants = []
    for zeros in combinations(range(w), r):
        values = [prod(j-z for z in zeros) for j in range(w+1)]
        total = sum(p*v for p, v in zip(pi, values))
        if total:
            cost = sum(pi[j]*max(0, values[j]/total) for j in range(w))
            candidates.append(cost)
        if min(values) >= 0:
            majorants.append((total/values[w], [v/total for v in values]))
    assert B == min(candidates)
    optimum, u = min(majorants)
    assert optimum == M
    if q <= Q(1, 2):
        assert sum(pi[j]*u[j] for j in range(w)) == B

        def binomial(n, i):
            return comb(n, i) * q**i * (1-q)**(n-i)

        # Conditional means for two probes with t shared bits.
        for t in range(w+1):
            given = [sum(binomial(w-t, l)*u[j+l] for l in range(w-t+1))
                     for j in range(t+1)]
            assert sum(binomial(t, j)*given[j] for j in range(t+1)) == 1
            assert sum(binomial(t, j)*given[j]**2 for j in range(t+1)) <= q**(-t)


def test_limits():
    count = 0
    for w in range(1, 7):
        for q in (Q(1, 5), Q(1, 3), Q(1, 2), Q(3, 5), Q(7, 8), Q(1)):
            for k in range(w, 2*w+1):
                r = k//2
                M, minimal = local_probability(w, q, r)
                B, sigma, pi = block_optimum(w, q, r)
                test_dual(w, q, r, pi, B, M)
                assert B <= 1 - q**w/M
                assert (B > 0) == (minimal == 0 and q < 1)
                if q <= Q(1, 2):
                    assert B == 1 - q**w/M
                    if k == 2*w-1:
                        assert B == 1-q
                if (w, q, k) == (3, Q(3, 5), 3):
                    assert B == Q(27, 50) < 1 - q**w/M
                if B > 0:
                    # Two conditionally independent blocks in a shared mode.
                    def moment(p, i):
                        return sum(mass * comb(j, i) for j, mass in enumerate(p))/comb(w, i)
                    left = [s/B for s in sigma]
                    right = [(e-s)/(1-B) for e, s in zip(pi, sigma)]
                    for i in range(w+1):
                        for j in range(min(w, k-i)+1):
                            value = B*moment(left, i)*moment(left, j)
                            value += (1-B)*moment(right, i)*moment(right, j)
                            assert value == q**(i+j)
                count += 1
    return count


if __name__ == '__main__':
    for n,d,R in [(7,2,3),(9,3,4)]:
        family = [A for A in range(1 << n) if A.bit_count()==2]
        for sign in (1,-1):
            alpha = test_bias(n,d,sign,family,R)
            print(f'bias n={n} q=1/{d} parity={sign:+d} miss={alpha}')
    mu = {a:Q(1,8) for a in range(64) if a.bit_count()==3
          and all((a&x).bit_count()==1 for x in (3,12,48))}
    for tau in (Q(1,4),Q(3,2)):
        loss = test_posterior(6,mu,3,2,Q(3,4),Q(1,2),tau)
        print(f'posterior n=6 width=3 tau={tau} mean loss={loss}')
    sub = {1:Q(1,4),2:Q(1,8),12:Q(1,8),0:Q(1,4)}
    loss = test_posterior(4,sub,2,2,Q(3,4),Q(1,3),Q(1,2))
    print(f'subprobability n=4 width=2 mean loss={loss}')
    print('local substitutions, terminal supports',test_substitution(6,list(mu),2,2))
    print('binary matrices with a unique least-weight top minor',test_rank())
    test_side_remark()
    print('product splitting, all outputs', test_sample_split(5,Q(2,5),Q(1,7)))
    print('finite trial budget states', test_trial_budgets())
    for q,h,d in [(2,4,2),(3,3,1)]:
        print(f'affine maps q={q} h={h} d={d}', test_first(q,h,d))
    for q,b,r in [(2,4,3),(3,3,2)]:
        print(f'Toeplitz q={q} b={b} r={r} differences, pairs, seeds', test_toeplitz(q,b,r))
    print('one-block optima, dual polynomials and shared modes', test_limits())
    print('All finite checks passed.')
