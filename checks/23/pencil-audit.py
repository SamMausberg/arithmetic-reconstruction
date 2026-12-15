"""Independent finite checks of the pencil arguments. Run with python3 and NumPy."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import isqrt, sqrt
from random import Random

import numpy as np

rng = Random(0x14DEC2026)
stat = Counter()


def cycles():
    # Enumerate every 3 by 3 support with a single Laurent monomial per
    # nonzero entry, exponents -1, 0, 1. Discard negative loops immediately.
    # For every set of vertices, examine the least valuation terms of its
    # principal determinant before collecting signs or reducing coefficients.
    groups = []
    for n in [1, 2, 3]:
        for I in combinations(range(3), n):
            terms = []
            for perm in permutations(I):
                terms.append(tuple(3*i+j for i, j in zip(I, perm)))
            groups.append(terms)
    for values in product([-1, 0, 1, 50], repeat=6):
        for x, y, z in product([0, 1, 50], repeat=3):
            a, b, c, d, e, f = values
            v = (x, a, b, c, y, d, e, f, z)
            costs = [[sum(v[k] for k in term) for term in G] for G in groups]
            stat["Laurent supports"] += 1
            if any(min(C) < 0 for C in costs):
                assert any(min(C) < 0 and C.count(min(C)) == 1 for C in costs)
                stat["negative cycles with uncancellable minors"] += 1
            else:
                dist = [0]*3
                for _ in range(2):
                    dist = [min(dist[j], *(dist[i]+v[3*i+j] for i in range(3)))
                            for j in range(3)]
                assert all(dist[j] <= dist[i]+v[3*i+j]
                           for i in range(3) for j in range(3))


def paths():
    ranks = []
    for A in range(512):
        rows = [(A >> (3*i)) & 7 for i in range(3)]
        span = {0}
        for u in rows:
            span |= {x ^ u for x in span}
        ranks.append(len(span).bit_length()-1)
    pairs = [(a, b, sum(b << (3*i) for i in range(3) if (a >> i) & 1))
             for a, b in product(range(1, 8), repeat=2)]
    for r in range(3):
        pivot = sum(1 << (4*i) for i in range(r))
        for P in combinations_with_replacement(pairs, 3):
            def is_path(S):
                return P[S[0]][0] >> r and P[S[-1]][1] >> r and all(
                    (P[i][1] & P[j][0] & ((1 << r)-1)).bit_count() & 1
                    for i, j in zip(S, S[1:]))
            def raises(S):
                A = pivot
                for i in S:
                    A ^= P[i][2]
                return ranks[A] > r
            for t in [1, 2, 3]:
                walks = [S for S in permutations(range(3), t) if is_path(S)]
                updates = [S for S in combinations(range(3), t) if raises(S)]
                if walks or updates:
                    assert sorted(tuple(sorted(w)) for w in walks) == updates
                    stat[f"shortest path length {t}"] += 1
                    break
            else:
                stat["no augmenting path"] += 1
            stat["binary rank augmentation triples"] += 1


def peel():
    # Every possible local integer triple in graphs with at most 40 vertices
    # per side, with e up to 40^2. d=0 leaves n independent of e.
    N = 40
    for e in range(N*N+1):
        for d in range(isqrt(e)+1):
            n = N if not d else min(N-d, e//d-d)
            for r in range(1, N):
                t = d - min(d, isqrt((r*d)**2//e)) if e else 0
                G = lambda k: max(0.0, sqrt(k)-r)**2
                assert 0 <= t <= d and d-t <= r
                assert t <= G(e)-G(e-d)+2+1e-9
                p = r-d+t
                assert not n or (p > 0 and n*r <= 3*N*p)
                stat["peeling charges and ratios"] += 1


class Field:
    """Ordinary prime or polynomial-basis GF(2^16)."""
    def __init__(self, p):
        self.p = p
        if p == 2:
            self.order = 65536
            self.log = np.full(65536, -1, dtype=np.int32)
            self.exp = np.zeros(131072, dtype=np.int64)
            g = 1
            for k in range(65535):
                assert self.log[g] == -1
                self.log[g] = k
                self.exp[k] = self.exp[k+65535] = g
                g <<= 1
                if g >= 65536:
                    g ^= 0x1100B
            assert g == 1
        else:
            self.order = p

    def mult(self, x, y):
        if self.p != 2:
            return (x*y) % self.p
        return np.where((x == 0) | (y == 0), 0, self.exp[self.log[x]+self.log[y]])

    def sub(self, x, y):
        return x ^ y if self.p == 2 else (x-y) % self.p

    def inv(self, x):
        assert x
        return self.exp[65535-self.log[x]] if self.p == 2 else pow(int(x), -1, self.p)

    def powers(self, x, k):
        v = [np.ones_like(x)]
        for _ in range(k-1):
            v.append(self.mult(v[-1], x))
        return np.column_stack(v)

    def rank(self, matrix):
        a = np.asarray(matrix, dtype=np.int64).copy()
        n, m = a.shape
        i = 0
        for j in range(m):
            nz = np.flatnonzero(a[i:, j])+i
            if not len(nz):
                continue
            k = nz[0]
            a[[i,k]] = a[[k,i]]
            selected = np.flatnonzero(a[i+1:, j])+i+1
            if len(selected):
                pivot = self.mult(a[i, j:], self.inv(a[i, j]))
                rem = self.mult(a[selected, j, None], pivot[None,:])
                a[selected,j:] = self.sub(a[selected,j:], rem)
            i += 1
            if i == n:
                break
        return i


def check_differential(F, W, A, B):
    n, l = A.shape
    unit = np.eye(l, dtype=np.int64)
    U = F.mult(A[:, :, None, None], unit[None, None, :, :])
    V = F.mult(B[:, None, :, None], unit[None, :, None, :])
    tangent = np.concatenate([U, V], axis=3)
    images = F.mult(W[:, :, None, None, None], tangent[:, None, :, :, :])
    full_matrix = images.transpose(0,4,1,2,3).reshape(2*l*n, -1)
    return F.rank(full_matrix)


def grid(F, l):
    a = np.vstack([np.eye(l, dtype=np.int64), np.ones(l, dtype=np.int64)])
    # The first l+1 relations are on columns. The next l are on rows.
    all_pairs = np.asarray(list(product(range(l+1), repeat=2)))
    A, B = [a[all_pairs[:,j]] for j in range(2)]
    W = np.zeros((len(A), 2*l+1), dtype=np.int64)
    for i,(r,c) in enumerate(all_pairs):
        W[i, c] = int(F.sub(0,1)) if r == l else 1
        if r < l:
            W[i, l+1+r] = int(F.sub(0,1)) if c == l else 1
    C = F.mult(A[:,:,None], B[:,None,:]).reshape(len(A),-1)
    assert F.rank(W) == 2*l+1
    assert F.rank(C) == l*l
    sums = F.mult(W[:,:,None],C[:,None,:])
    total = np.bitwise_xor.reduce(sums,axis=0) if F.p == 2 else sums.sum(axis=0)%F.p
    assert not np.any(total)
    assert check_differential(F,W,A,B) == (2*l+1)*l*l
    stat[f"base grids in char {F.p}"] += 1


def fibers(F, l, h):
    d, D = l*l, 2*l-1
    m = (d*h+D-1)//D
    t,s = divmod(m,l)
    p = h*l-m
    u = p-t*(l-1)
    assert t >= l
    # psi(z)=z^l when separable, psi(z)=z^l-z otherwise.
    # Construct over the specified field. Roots of the remaining factors
    # need not be rational, since we check the actual tangent matrix.
    values = {}
    while len(values) < m:
        z = rng.randrange(1,F.order)
        y = int(F.powers(np.array([z]),l+1)[0,l])
        if not l % F.p:
            y = int(F.sub(y,z))
        if y:
            values[y] = z
    W = F.powers(np.array(list(values)),h)
    B = F.powers(np.array(list(values.values())),l)
    A = np.asarray([np.eye(l,dtype=np.int64)[i] for i in range(l)
                    for j in range(t+(i<s))])
    baseline = check_differential(F,W,A,B)
    assert baseline == h*d-(l-s)*max(u,0), (F.p,l,h,baseline)
    if u > 0:
        assert 0 < u < s and l-1-u >= l-s
        for _ in range(5):
            Ap = A.copy()
            for i in range(s*(t+1)):
                for j in range(s,l):
                    Ap[i,j] = rng.randrange(F.order)
            if check_differential(F,W,Ap,B) == h*d:
                break
        else:
            raise AssertionError((F.p,l,h,"failure of full rank"))
        stat[f"nontrivial group couplings in char {F.p}"] += 1
    stat[f"fiber differentials in char {F.p}"] += 1


def gram():
    # Complex frame examples. Each block of r+1 columns has a one-dimensional
    # kernel. Split its coefficients into two factors with equal magnitudes
    # to make the scaled projection diagonals equal without an optimizer.
    R = np.random.default_rng(772972)
    def frame(r,k,simplex):
        n = k*(r+1)
        U = R.normal(size=(r,n)) + 1j*R.normal(size=(r,n))
        if simplex:
            U = np.exp(2j*np.pi*np.outer(np.arange(1,r+1),np.arange(n))/n)
        U /= np.linalg.norm(U,axis=0)
        A = np.zeros((k,n),dtype=complex)
        B = A.copy()
        for i in range(k):
            g = slice(i*(r+1),(i+1)*(r+1))
            c = np.linalg.svd(U[:,g],full_matrices=True)[2][-1].conj()
            A[i,g] = np.sqrt(np.abs(c))
            B[i,g] = c / A[i,g]
        assert np.linalg.norm(U @ (A*B).T) < 2e-12
        return U,A,B
    def projection(A):
        return A.conj().T @ np.linalg.solve(A@A.conj().T,A)
    for r in range(1, 9):
        for k in [1,2]:
            for simplex in ([True,False] if k == 1 else [False]):
                n = (r+1)*k
                m = k**2
                U,A,B = frame(r,k,simplex)
                V,C,D = frame(r,k,simplex)
                P = projection(np.kron(A,C))
                Q = projection(np.kron(B,D))
                assert np.max(abs(P.diagonal()-Q.diagonal())) < 2e-12
                u,v = U.conj().T@U,V.conj().T@V
                mu = max(np.max(abs(x-np.eye(n))) for x in [u,v])
                Z = np.kron(u,v)*P*Q
                L = np.trace(Z).real
                same_i = np.kron(np.eye(n),np.ones((n,n))).astype(bool)
                same_j = np.kron(np.ones((n,n)),np.eye(n)).astype(bool)
                for block,expected in [(same_i,0),(same_j,0),(~same_i & ~same_j,L),
                                       (same_i & ~same_j,-L),(~same_i & same_j,-L)]:
                    assert abs(Z[block].sum()-expected) < 2e-11
                assert m <= (n*mu/(1+mu))**2 + 2e-11
                if simplex or r == 1:
                    assert abs(m-(n*mu/(1+mu))**2) < 2e-11
                    stat["coherence equalities"] += 1
                stat["complex Gram examples"] += 1


def main():
    gram()
    cycles()
    paths()
    peel()
    for p in [2, 65521]:
        F = Field(p)
        for l in range(2, 7):
            grid(F,l)
        for l in range(2,6):
            for h in range(2*l-1, 2*(2*l-1)):
                fibers(F,l,h)
    for k,v in sorted(stat.items()):
        print(f"{k}: {v}")


if __name__ == "__main__":
    main()
