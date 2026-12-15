"""Decide finite implications of M:g:r, S:g:r and C:h over F_q. Python 3.10+."""
import argparse
from math import lcm


def characteristic(q):
    if q < 2:
        raise ValueError('q must be a prime power')
    p = 2
    while p * p <= q and q % p:
        p += 1
    if q % p:
        p = q
    while q % p == 0:
        q //= p
    if q != 1:
        raise ValueError('q must be a prime power')
    return p


def parse(raw):
    kind, *args = raw.split(':')
    args = list(map(int, args))
    if kind == 'C' and len(args) == 1:
        args = [1] + args
    elif kind not in ('M', 'S') or len(args) != 2:
        raise ValueError('expected M:g:r, S:g:r or C:h')
    if min(args) < 1:
        raise ValueError('all parameters must be positive')
    return kind, *args


def divisors(g):
    return [i for i in range(1, g+1) if g % i == 0]


def demands(q, test):
    p = characteristic(q)
    kind, g, r = test
    if kind == 'C':
        return frozenset((0, n) for n in range(2, r) if (n - 1) % (q - 1))
    if kind == 'M':
        orders = range(r)
    elif kind == 'S':
        orders = [i for i in range(1, r+1) if i % p]
    else:
        raise ValueError(kind)
    return frozenset((f, n) for f in [0] + divisors(g) for n in orders if f or n >= 2)


def union(q, tests):
    return frozenset().union(*(demands(q, test) for test in tests))


def witness(q, tests, missing):
    f, n = missing
    degree = lcm(*(g for _, g, _ in tests))
    height = max([2] + [r if kind == 'C' else 2*r for kind, _, r in tests])
    L = degree
    while L < height.bit_length() and q ** L < height:
        L += degree
    if f == 0:
        mask = '(1 - z^(Q-1))'
    else:
        terms = ['z^(Q-1)', f'(1 - (z^({q}^{f}) - z)^(Q-1))']
        terms.extend(f'(z^({q}^{d}) - z)^(Q-1)' for d in divisors(f) if d < f)
        mask = ' * '.join(terms)
    return f'Q = {q}^{L}, z = X^Q\nT(X) = X + (X - z)^{n} * {mask}'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('q', type=int)
    parser.add_argument('given', nargs='*', type=parse)
    parser.add_argument('--ask', nargs='+', required=True, type=parse)
    args = parser.parse_args()
    have = union(args.q, args.given)
    need = union(args.q, args.ask)
    missing = sorted(need - have)
    if not missing:
        print('YES. All', len(need), 'required coordinates are covered.')
    else:
        print('NO. Uncovered (centre degree, order) pairs, with degree 0 for zero:', missing)
        print('A polynomial satisfying the premises and violating the conclusion is')
        print(witness(args.q, args.given + args.ask, missing[0]))


if __name__ == '__main__':
    main()
