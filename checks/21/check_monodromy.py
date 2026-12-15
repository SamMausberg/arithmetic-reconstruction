#!/usr/bin/env python3
"""Exact numerical checks for Monodromy of diagonal completions. Python 3.9+."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, prod


def require(condition):
    if not condition:
        raise ArithmeticError("verification failed")


def certificate():
    """The 120 by 120 Gram matrix in lexicographic Pluecker coordinates."""
    n = 10
    first_row = [0, 2, 6, 14, -8, 11, -16, -2, -12, 10]
    index = {t: i for i, t in enumerate(combinations(range(n), 3))}
    size = len(index)
    gram = [[0] * size for _ in range(size)]

    def entry(i, j, k):
        i, j, k = i % n, j % n, k % n
        sign = (j-i)*(k-i)*(k-j)
        if sign == 0:
            return 0, 0
        return index[tuple(sorted((i, j, k)))], (1 if sign > 0 else -1)

    for i in range(n):
        for k in range(n):
            row = [0] * size
            for j in range(n):
                a, sign = entry(i, j, k)
                row[a] += sign * first_row[(j-i) % n]
            for a in range(size):
                if row[a]:
                    for b in range(size):
                        gram[a][b] += 1000 * row[a] * row[b]

        for r, offsets, weight in [
            (1, (0, 3, 6, 9), -10),
            (1, (0, 4, 6, 9), -12),
            (1, (2, 3, 7, 9), -20),
            (1, (3, 5, 8, 9), -4),
            (1, (4, 5, 7, 9), 22),
            (2, (0, 5, 7, 9), -9),
            (2, (3, 5, 8, 9), 5),
            (3, (1, 2, 5, 9), -15),
            (3, (1, 6, 8, 9), 9),
            (3, (2, 3, 6, 8), 14),
            (3, (2, 5, 7, 9), 10),
            (3, (2, 6, 7, 9), -8),
            (3, (5, 6, 8, 9), -16),
            (3, (5, 7, 8, 9), 14),
            (4, (0, 1, 2, 7), 13),
            (4, (1, 2, 5, 6), 7),
            (4, (1, 4, 5, 9), 4),
            (5, (0, 1, 3, 8), 16),
            (5, (0, 2, 8, 9), 5),
            (5, (2, 4, 8, 9), -5),
        ]:
            indices = [i+d for d in offsets]
            for k, j in enumerate(indices):
                a, s = entry(i, i+r, j)
                b, t = entry(*(indices[:k]+indices[k+1:]))
                value = weight * (-1)**k * s * t
                gram[a][b] += value
                gram[b][a] += value
    return gram


def leading_minors(gram):
    """Bareiss elimination, storing only the upper triangle after the first step."""
    n = len(gram)
    require(all(gram[i][j] == gram[j][i] for i in range(n) for j in range(i)))
    previous = 1
    for k in range(n):
        pivot = gram[k][k]
        require(pivot > 0)
        yield pivot
        for i in range(k+1, n):
            for j in range(i, n):
                gram[i][j], remainder = divmod(
                    pivot*gram[i][j] - gram[k][i]*gram[k][j], previous
                )
                require(remainder == 0)
        previous = pivot


@lru_cache(maxsize=None)
def chains(shape, strict):
    if not shape:
        return 1
    result = 0
    for i, x in enumerate(shape):
        if i+1 < len(shape) and x-1 < shape[i+1]+int(strict):
            continue
        child = shape[:i] + ((x-1,) if x > 1 else ()) + shape[i+1:]
        result += chains(child, strict)
    return result


def symmetric(s):
    n = comb(s+1, 2)
    denominator = prod(factorial(s-i)*comb(2*i+1, i) for i in range(s))
    return Fraction(factorial(n), denominator)


def ordinary(s):
    return factorial(s*s)*prod(Fraction(factorial(i), factorial(s+i)) for i in range(s))


def projection(n, s, p):
    def gamma(m):
        return prod(Fraction(comb(m+i, s-i), comb(2*i+1, i)) for i in range(s))
    return sum((-1)**j*comb(p, j)*gamma(n-j) for j in range(p+1))


def main():
    minors = list(leading_minors(certificate()))
    require(len(minors) == 120)
    print("Positive leading minors:", len(minors))
    print("First three:", *minors[:3])
    print("Determinant:", minors[-1])
    shifted = [[9*x - int(i == j) for j, x in enumerate(row)]
               for i, row in enumerate(certificate())]
    lower = list(leading_minors(shifted))
    require(len(lower) == 120)
    print("Positive leading minors for 9M - I:", len(lower))
    print("s   symmetric   ordinary   symmetric discriminant   ordinary discriminant")
    for s in range(1, 7):
        n = comb(s+1, 2)
        d = symmetric(s)
        a = ordinary(s)
        require(d == projection(n, s, n) == chains(tuple(range(s, 0, -1)), True))
        require(a == chains((s,)*s, False))
        print(s, d, a, d*n*((s-3)*n+s+1)/4, a*s*s*((s-2)*s*s+s)/2)
    for n, s, degree in [(9, 5, 4368), (9, 4, 54), (8, 4, 98)]:
        require(projection(n, s, n) == degree)
        print("Projection", n, n-s, degree)


if __name__ == "__main__":
    main()
