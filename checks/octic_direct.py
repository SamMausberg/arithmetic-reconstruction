"""Recompute the final congruence via the integral power basis."""


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def mul(x, y):
    return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])


def sc(k, x):
    return (k * x[0], k * x[1])


def norm(x):
    return x[0] * x[0] + x[0] * x[1] - x[1] * x[1]


def sub(x, y):
    return add(x, sc(-1, y))


z = (-1, 2)


def mult(A, B):
    C = [(0, 0)] * 4
    for i, x in enumerate(A):
        for j, y in enumerate(B):
            a = mul(x, y)
            if i + j >= 4:
                a = mul(z, a)
            C[(i + j) % 4] = add(C[(i + j) % 4], a)
    return C


def det(M):
    q = 1
    s = 1
    for i in range(7):
        j = next((j for j in range(i, 8) if M[j][i]), None)
        if j == None:
            return 0
        if j != i:
            s = -s
            M[j], M[i] = M[i], M[j]
        for j in range(i + 1, 8):
            for k in range(i + 1, 8):
                M[j][k] = (M[i][i] * M[j][k] - M[i][k] * M[j][i]) // q
        q = M[i][i]
    return M[-1][-1] * s


def index(A):
    X = [(1, 0)] + [(0, 0)] * 3
    P = []
    for j in range(8):
        P.append([x[0] for x in X] + [x[1] for x in X])
        X = mult(X, A)
    return det(P)


def possible_direct(U, V, D, modulus):
    P = sub(mul(U, U), mul(z, mul(V, V)))
    h = sub(mul(D, D), mul(U, V))
    B = add(mul(P, P), sc(4, mul(z, mul(h, h))))
    denominator = norm(P) * norm(B)
    for j in range(modulus):
        I = index([(0, j), U, D, V])
        c, remainder = divmod(I, denominator)
        assert remainder == 0
        if c % modulus == 1:
            return True
    return False
