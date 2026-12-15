"""Rational certificate for the finite example in paper PM. Python 3.8+."""
from fractions import Fraction as Q
from math import comb, factorial, isqrt


def half_power_bound(a, upper):
    # (a/2)^(9/2) = a^4 sqrt(2a) / 32
    scale = 10**8
    root = isqrt(2 * a * scale**2)
    return Q(a**4 * (root + int(upper)), 32 * scale)


def shifted_average(k, upper):
    return sum(half_power_bound(abs(5 + s * 2 * k), upper) for s in (-1, 1)) / 2


def rare_jumps_lower(n=300):
    # Discard all outcomes with more than twelve nonzero summands.
    value = 0
    for j in range(13):
        mass = Q(comb(n, j) * (n - 1)**(n-j), n**n)
        conditional = sum(comb(j, i) * shifted_average(2*i - j, False)
                          for i in range(j + 1)) / 2**j
        value += mass * conditional
    return value


def poisson_upper():
    partial = sum(shifted_average(k - 1, True) / factorial(k) for k in range(18))
    tail = Q(10 * 21**5, 9 * factorial(18))
    return (partial + tail) / sum(Q(1, factorial(k)) for k in range(19))


if __name__ == '__main__':
    lhs, rhs = rare_jumps_lower(), poisson_upper()
    assert lhs > Q(154936, 1000)
    assert rhs < Q(154932, 1000)
    print("Rare jumps > 154.936 > 154.932 > centered Poisson")
