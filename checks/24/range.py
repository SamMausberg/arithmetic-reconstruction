"""Independently lift addition on the source in §§7.10 and 7.11.

Use Z_p[pi]/(pi^e-p), e=(p-1) sum p^(b-i) tau_i, and the digit
basis in each factor. The implicit equations determine the coproduct
by iteration. The full tensor expansion tests the first ramification at which a
list works, down to a valuation of one.
"""
from functools import lru_cache
from itertools import product
from math import comb


def verify(p, tau, extra=(), *, at=None):
    n = len(tau)
    e = (p - 1) * sum(p**i * t for i, t in enumerate(reversed(tau)))
    maximum = e
    if at is not None:
        e = at
    # For a passing list (p-1)t_i <= e. The tensor digit degree
    # costs at most 2*n*e and at most twice the common upper bound.
    # For a failing list we need the term of
    # valuation e + tau_j - tau_1. Work beyond both cutoffs.
    precision = max(min(2*n, 2*maximum//e)+1, 2 + (tau[-1]-tau[0])//e)
    modulus = p**precision
    arrows = [(i, i+1, tau[i+1]-tau[i]) for i in range(n-1)] + list(extra)
    rows = [[(j, k) for a, j, k in arrows if i == a] for i in range(n)]

    @lru_cache(None)
    def normal(d):
        """Reduce powers of variables in both tensor factors."""
        for i, exponent in enumerate(d):
            if exponent >= p:
                terms = []
                for j, k in [(i % n, 0)] + rows[i % n]:
                    new = list(d)
                    new[i] -= p
                    new[j + n*(i//n)] += 1
                    terms.extend((a, b+k) for a, b in normal(tuple(new)))
                return tuple(terms)
        return ((d, 0),)

    def add(out, d, k, c):
        """Collect one term in the sparse polynomial out."""
        if k >= precision*e:
            return
        j, k = divmod(k, e)
        key = d, k
        a = (out.get(key, 0) + c*p**j) % modulus
        if a:
            out[key] = a
        else:
            out.pop(key, None)

    def mul(P, Q):
        out = {}
        for (d, k), a in P.items():
            for (f, l), b in Q.items():
                for m, j in normal(tuple(x+y for x, y in zip(d, f))):
                    add(out, m, k+l+j, a*b)
        return out

    def primitive(i):
        return {(tuple(int(j == h) for j in range(2*n)), 0): 1
                for h in (i, i+n)}

    delta = [{} for _ in tau]
    for i in reversed(range(n)):
        z = primitive(i)
        for _ in range(precision*e+1):
            new = z
            for _ in range(p-1):
                new = mul(new, z)
            for j, loss in rows[i]:
                for (d, k), c in delta[j].items():
                    add(new, d, k+loss, -c)
            if z == new:
                break
            z = new
        else:
            raise ArithmeticError("Hensel iteration did not stabilize")
        delta[i] = z

    def valuation(a):
        v = 0
        while a % p == 0:
            v += 1
            a //= p
        return v

    def chains(prefix):
        if len(prefix) == n:
            yield prefix
            return
        i = len(prefix)
        for t in range(tau[i], tau[i]-tau[i-1]+p*prefix[-1]+1):
            yield from chains(prefix+(t,))

    sums = set()
    count = 0
    for t in chains((tau[0],)):
        if any(t[j] > p*t[i]+k for i, j, k in extra):
            continue
        sums.add(sum(t))
        count += 1
        obstruction = False
        for i, cop in enumerate(delta):
            for (d, k), c in cop.items():
                cost = sum(x*y for x, y in zip(d, t+t))
                if k + e*valuation(c) + t[i] < cost:
                    obstruction = True
        bound = max(p*t[i]-tau[i] for i in range(n))
        assert obstruction == (e < bound), (p, tau, t, e, bound)

    if not extra:
        assert sums == set(range(sum(tau), maximum//(p-1)+1))
    if at is not None:
        return count
    print(f"p={p}, tau={tau}, extra={extra}, e={e}: {count} lists, {len(sums)} sums")


def carries():
    # Legendre's formula versus actual cyclic weight differences.
    tests = 0
    for p in [2, 3, 5]:
        for n in [1, 2, 3]:
            for w in product(range(1, 5), repeat=n):
                k = [p*w[i]-w[(i+1) % n] for i in range(n)]
                if min(k) < 0:
                    continue
                def weight(a):
                    ans = i = 0
                    while a:
                        a, d = divmod(a, p)
                        ans += w[i % n]*d
                        i += 1
                    return ans
                for m in range(1, n+1):
                    for a in range(1, p**m):
                        c = comb(p**m, a)
                        v = 0
                        while c % p == 0:
                            c //= p
                            v += 1
                        delta = weight(a)+weight(p**m-a)-w[m % n]
                        assert 0 <= delta <= v*max(k)
                        if a == p**(m-1):
                            assert v == 1 and delta == k[m-1]
                        tests += 1
    print(f"Binomial terms checked: {tests}")



def teichmuller():
    """Collect all equal tensor monomials before checking the costs."""
    tests = 0
    for p, n in [(2, 1), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2)]:
        q = p**n
        def normal(a):
            return 0 if a == 0 else 1+(a-1)%(q-1)
        expansion = {(1, 0): 1, (0, 1): 1}
        residue = p**4
        for m in range(1, 4+n+1):
            # pth power in the tensor square of R[x]/(x^q-x).
            out = {(0, 0): 1}
            for _ in range(p):
                new = {}
                for (a, b), c in out.items():
                    for (i, j), u in expansion.items():
                        key = normal(a+i), normal(b+j)
                        new[key] = (new.get(key, 0)+c*u) % residue
                out = {k: v for k, v in new.items() if v}
            expansion = out
            if m <= 4:
                continue
            j = (m-1) % n
            assert out[p**j, (p-1)*p**j] % (p*p) == p
            for w in product(range(1, 5), repeat=n):
                k = [p*w[i]-w[(i+1) % n] for i in range(n)]
                if min(k) < 0:
                    continue
                costs = [sum((a//p**i % p)*w[i] for i in range(n))
                         for a in range(q)]
                for (a, b), c in expansion.items():
                    v = sum(c % p**l == 0 for l in range(1, 4))
                    assert costs[a]+costs[b]-w[m % n] <= v*max(k)
                    tests += 1
    print(f"Collected tensor coefficients checked: {tests}")


def determinant():
    # For p=2, tau=(1,1,1), long arrow 1->3, all three nonzero
    # parameters in F4 fail. Check F8 separately, in the compositum.
    def mul(x, y):
        result = 0
        while y:
            if y & 1:
                result ^= x
            x <<= 1
            if x >= 64:
                x ^= 0b1000011  # X^6 + X + 1
            y >>= 1
        return result

    def frobenius(x, r):
        for _ in range(r):
            x = mul(x, x)
        return x

    choices = [x for x in range(64) if frobenius(x, 2) == x]
    assert len(choices) == 4
    for r in (1, 2, 3):
        field = [x for x in range(1, 64) if frobenius(x, r) == x]
        assert len(field) == 2**r-1
        good = sum(all(mul(lam, y ^ 1) != 1 for y in choices) for lam in field)
        print(f"Units with invertible determinant in F_{2**r}: {good} of {len(field)}")
        assert good == (6 if r == 3 else 0)


if __name__ == "__main__":
    carries()
    teichmuller()
    determinant()
    for p, tau in [(2,(1,)), (2,(1,2)), (2,(2,3)), (3,(1,1)),
                   (3,(1,2)), (2,(1,1,1)), (2,(1,2,3)), (2,(2,2,4))]:
        verify(p, tau)
    verify(2, (1,2,3), ((0,2,2),))
    trials = 0
    for p, tau in [(2,(1,)), (2,(1,2)), (2,(2,3)), (3,(1,1)),
                   (3,(1,2)), (2,(1,1,1)), (2,(1,2,3)), (2,(2,2,4))]:
        maximum = (p - 1) * sum(p**i * t for i, t in enumerate(reversed(tau)))
        for e in range(1, maximum+1):
            trials += verify(p, tau, at=e)
    for p, tau in [(2,(1,1,1,1)), (2,(1,1,2,3)), (3,(1,1,1)),
                   (3,(1,2,3)), (5,(1,1))]:
        maximum = (p - 1) * sum(p**i * t for i, t in enumerate(reversed(tau)))
        for e in (maximum-1, maximum):
            trials += verify(p, tau, at=e)
    print(f"Individual ramification tests: {trials}")
