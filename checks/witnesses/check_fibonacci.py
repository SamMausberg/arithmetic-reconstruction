"""All-characteristic witnesses for the irrational dimension ratio argument.

A partial permutation is a finite dictionary {input_index: output_index}.
An absent key means that the basis vector goes to zero. Checking compositions
by dictionaries proves equality of the corresponding 0-1 matrices in every
characteristic. The nonzero error is one missing diagonal one.
"""
from itertools import chain


def fibs(k):
    f = [0, 1]
    while len(f) <= k+4:
        f.append(f[-1]+f[-2])
    return f


def prod(*maps):
    if len(maps) == 1:
        return maps[0]
    a, b = maps[0], prod(*maps[1:])
    return {x: a[y] for x, y in b.items() if y in a}


def inverse(a):
    b = {y: x for x, y in a.items()}
    assert len(a) == len(b)
    return b


def test(k):
    f = fibs(k)
    n = f[k+4]-2
    coords = iter(range(n))

    def blocks(a):
        a += [0]
        return [tuple(next(coords) for _ in range(j+1))
                for j in reversed(range(len(a)-1))
                for _ in range(a[j]-a[j+1])]

    X = blocks([f[k-j+1] for j in range(k+1)])
    Y = blocks([f[k-j] for j in range(k+1)])
    assert next(coords, None) is None
    E = {i: i for i in chain.from_iterable(X)}
    F = {i: i for i in chain.from_iterable(Y)}
    assert len(E) == f[k+3]-1 and len(F) == f[k+2]-1
    T = {q: p for c in X+Y for p, q in zip(c, c[1:])}

    def shorten(chains):
        return sorted([c[:-1] for c in chains if len(c) > 1],
                      key=len, reverse=True)

    def match(first, second):
        assert len(first) == len(second)
        assert all(len(a) <= len(b) for a, b in zip(first, second))
        return {x: y for a, b in zip(first, second) for x, y in zip(a, b)}

    A, C = match(shorten(X+Y), X), match(shorten(X), Y)
    B, D = inverse(A), inverse(C)
    U, V = prod(A, T), prod(C, T, E)
    J, K = inverse(U), inverse(V)
    equations = [(prod(E,E), E), (prod(T,E), prod(E,T)),
                 (prod(E,U), U), (prod(F,V), V),
                 (prod(U,J), E), (prod(V,K), F),
                 (U, prod(A,T)), (V, prod(C,T,E)),
                 (prod(B,U), T), (prod(D,V), prod(T,E)),
                 (prod(T,U), prod(U,T)), (prod(T,V), prod(V,T))]
    for j, (left, right) in enumerate(equations):
        if j == 4:
            assert left.items() <= right.items() and len(left)+1 == len(right)
        else:
            assert left == right
    for m in range(k+3):
        assert len(prod(*([T]*m+[E]))) == sum(max(len(c)-m, 0) for c in X)
        assert len(prod(*([T]*m+[F]))) == sum(max(len(c)-m, 0) for c in Y)
    # On [0,infinity), t^2 + t is strictly increasing and q^2 + q = 1.
    # Prove the two bounds by squaring integers, keeping the ratio below
    # a display value only. UJ-E is the single error and has weight two.
    weights = [1, 4] + [2]*8 + [3]*2
    assert 1 + sum(weights) == 28
    rank = len(E) + weights[4]
    assert n*n <= rank*(rank+n)
    assert rank <= 4 or (rank-4)*(rank-4+n) <= n*n
    assert len(E) <= 2 or (len(E)-2)*(len(E)-2+n) <= n*n
    print(f"k={k:2d} n={n:6d} rank(E)={len(E):6d} delta=1 ratio={len(E)/n:.10f}")


if __name__ == "__main__":
    for k in list(range(1, 11))+[12, 14, 16, 18]:
        test(k)
