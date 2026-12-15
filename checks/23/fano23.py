"""Check the local certificate in 'The second bit of a tensor power'."""
from functools import reduce
from operator import xor

# a + b alpha represented by a + 2b, with alpha^2 = alpha + 1.
mul = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))


def total(xs):
    return reduce(xor, xs, 0)


def product(A, B):
    return [[total(mul[x][y] for x, y in zip(u, v)) for v in zip(*B)]
            for u in A]


def entrywise(A, B, operation):
    return [[operation(x, y) for x, y in zip(u, v)] for u, v in zip(A, B)]


def determinant(A):
    # Laplace expansion in characteristic two
    if not A:
        return 1
    return total(mul[x][determinant([row[:j] + row[j+1:] for row in A[1:]])]
                 for j, x in enumerate(A[0]) if x)


indices = range(1, 8)
H = [[1] + [(i >> j) & 1 for j in range(3)] for i in indices]
L = [[(i & j).bit_count() for j in indices] for i in indices]
B = [[x % 2 for x in row] for row in L]
Q = [[x // 2 for x in row] for row in L]
I = [[int(i == j) for j in range(4)] for i in range(4)]
Pi = [[0, 3, 1, 2], [0, 1, 2, 3], [3, 2, 2, 1], [2, 1, 1, 3]]
assert product(Pi, Pi) == Pi
complement = entrywise(I, Pi, xor)
for A in (Pi, complement):
    assert any(determinant([[A[i][j] for j in (a, b)] for i in (c, d)])
               for a in range(4) for b in range(a)
               for c in range(4) for d in range(c))
# The two complementary idempotents each have rank at least two, hence two.
R, T = [product(product(H, A), list(zip(*H))) for A in (Pi, complement)]
P = entrywise(B, R, lambda x, y: mul[x][y])
assert P == entrywise(B, T, lambda x, y: mul[x][y])
assert all(total(v) == 0 for v in P)
assert all(total(v) == 0 for v in zip(*P))
minor = determinant([row[:6] for row in P[:6]])
assert minor != 0
D = entrywise(Q, entrywise(R, T, xor), lambda x, y: mul[x][y])
assert sum(map(sum, D)) == 9
assert all(sum(row) == 4 for row in B)
print("Fano witness passed. Leading minor =", minor, "and D has weight 9.")
