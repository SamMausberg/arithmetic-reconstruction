"""Finite-pass optimizer from Finding an optimal subspace by sums and intersections.

Run this file directly for three examples. A space is a tuple of reduced basis
rows. The field is Q if p=0, or a prime field otherwise. Arithmetic is exact.
The pass bound is a worst-case guarantee, not a practical speed claim.
"""
from fractions import Fraction
from functools import lru_cache
from math import isqrt

def one_step(flag, K, join, meet):
    """Compressed simultaneous step. flag is [(degree, cumulative space), ...]."""
    out = []
    def emit(h, space):
        if out and out[-1][0] == h:
            out[-1] = h, space
        else:
            out.append((h, space))
    prev = ()  # zero in both implementations in this directory
    for j, current in flag:
        mid = join(prev, meet(current, K))
        if mid != prev:
            emit(j, mid)
        if mid != current:
            emit(j + 1, current)
        prev = current
    return out

def rounds(n, k, integer):
    C = Fraction(k*(n-1),2)
    return int((n if integer else n*n)*2*C)+1, C

def cut(n, full, members, join, meet, c):
    """Theorem 1.1. Any exact rational parameter is first rounded down on the grid."""
    c = Fraction(c)
    if not n or c < 0:
        return ()
    k = len(members)
    if c >= k:
        return full
    c = max(Fraction(int(c*i), i) for i in range(1, n+1))
    r, C = rounds(n, k, c.denominator == 1)
    flag = [(0, full)]
    for _ in range(r):
        for K in members:
            flag = one_step(flag, K, join, meet)
    return next((U for h, U in reversed(flag) if h <= int(r*c+C)), ())

class Spaces:
    def __init__(self, n, p=0):
        if n < 0 or p < 0 or p == 1 or any(p % i == 0 for i in range(2,isqrt(p)+1)):
            raise ValueError('Use a nonnegative dimension and zero or a prime.')
        self.n, self.p = n, p
        self.top = tuple(self.unit(i) for i in range(n))
        self.join = lru_cache(maxsize=16384)(self._join)
        self.meet = lru_cache(maxsize=16384)(self._meet)
        self.perp = lru_cache(maxsize=8192)(self._perp)

    def unit(self, i):
        return tuple(int(j == i) for j in range(self.n))

    def basis(self, rows):
        p = self.p
        norm = (lambda x: x % p) if p else Fraction
        a = [[norm(x) for x in row] for row in rows]
        if any(len(row) != self.n for row in a):
            raise ValueError('row length')
        r = 0
        for j in range(self.n):
            pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
            if pivot is None:
                continue
            a[pivot], a[r] = a[r], a[pivot]
            factor = pow(a[r][j],-1,p) if p else 1/a[r][j]
            a[r] = [norm(factor*x) for x in a[r]]
            for i, row in enumerate(a):
                if i != r and row[j]:
                    a[i] = [norm(x-row[j]*y) for x,y in zip(row,a[r])]
            r += 1
        return tuple(tuple(row) for row in a[:r])

    def _join(self, A, B):
        if not A or A == B or len(B) == self.n:
            return B
        if not B or len(A) == self.n:
            return A
        return self.basis(A+B)

    def _perp(self, A):
        piv = {next(i for i,x in enumerate(row) if x):row for row in A}
        return self.basis([(-piv[i][j] if i in piv else int(i==j))
                            for i in range(self.n)] for j in range(self.n) if j not in piv)

    def _meet(self, A, B):
        if not A or A == B or len(B) == self.n:
            return A
        if not B or len(A) == self.n:
            return B
        return self.perp(self.join(self.perp(A), self.perp(B)))

    def optimizer(self, members, c):
        return cut(self.n, self.top, list(members), self.join, self.meet, c)

def shrunk(matrices, p=0):
    """Square matrices, ordinary row-major storage, acting on columns.

    Return the largest maximizer U, the sum of its images, and nc-rank.
    The matrix list is nonempty. The proof uses the zero graph as an extra axis.
    """
    n = len(matrices[0])
    if any(len(M) != n or any(len(r) != n for r in M) for M in matrices):
        raise ValueError("expected square matrices of the same size")
    spaces = Spaces(2*n, p)
    X, Y = spaces.top[:n], spaces.top[n:]
    graphs = [X] + [spaces.basis(X[j][:n] + tuple(M[i][j] for i in range(n))
                     for j in range(n)) for M in matrices]
    h = len(matrices)
    ans = spaces.optimizer(graphs*2+[Y]*(2*h), 2*h+1)
    U = [row[:n] for row in ans if any(row[:n])]
    V = [row[n:] for row in ans if any(row[n:])]
    return U, V, n-len(U)+len(V)

if __name__ == '__main__':
    for p in (0, 2, 5):
        U, V, r = shrunk([[[1,0],[0,0]], [[0,1],[0,0]]], p)
        print('Q' if not p else 'F_'+str(p), 'dimensions', len(U), len(V), 'nc-rank', r)

