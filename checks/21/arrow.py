"""Paper 8, §2.7. Exact Laurent polynomial checks over Z/8.

These verify the two arrows, their comparison after reduction, and the
persistent coefficient for the indicated iterates. The isomorphism lifting
argument over the algebraic closure is in the paper.
"""

def add(*items):
    d = {}
    for item in items:
        for i, a in item.items():
            d[i] = (d.get(i, 0) + a) % 8
    return {i: a for i, a in d.items() if a}

def u(i=0, a=1):
    return add({i: a})

def mul(*items):
    result = u()
    for item in items:
        result = add(*({i+j: a*b} for i, a in result.items() for j, b in item.items()))
    return result

def neg(item):
    return mul(u(0, -1), item)

def sigma(item, r=1):
    return {i << r: a for i, a in item.items()}

def order(item):
    return min(item, default=float('inf'))

E = add(u(0, 2), u(1, -2), u(2))
Y = add(u(2), u(1, 2))
v = add(u(2), u(1, -1))
Y2 = add(Y, u(2, 4))
tau = mul(u(0, 2), Y)
obstruction = mul(E, tau)
z = add(obstruction, mul(u(9), E))

# Compatibility of both choices of the extra arrow and both extensions.
for y in (Y, Y2):
    assert sigma(y) == add(mul(E, y), mul(u(0, 4), v))
assert sigma(tau) == obstruction
assert add(mul(add(u(), tau), Y2), neg(Y)) == obstruction
assert mul(add(u(), tau), add(u(), neg(tau), mul(tau, tau))) == u()
print("Two Frobenius-compatible arrows and the comparison modulo 2EY checked.")

# Exact inverse of E in (Z/8)[u,u^(-1)] by the three-term expansion.
p = add(u(-2, 2), u(-1, -2))
invE = mul(u(-2), add(u(), neg(p), mul(p, p)))
assert mul(E, invE) == u()
assert mul(invE, sigma(tau)) == tau
invD = u()
for r in range(1, 13):
    invD = mul(invD, sigma(invE, r-1))
    diff = add(mul(invD, sigma(z, r)), u(2, -4))
    assert order(diff) >= 2**r
    for j in range(1, 6):
        assert order(mul(invD, sigma(z, r+j))) >= 2**r
print("Orders after subtracting the persistent term are at least 2^r for 1 <= r <= 12 and 0 <= j <= 5.")
