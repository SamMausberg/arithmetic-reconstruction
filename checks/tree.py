"""All subchains in rank two. Run without arguments for the checks.

python3 checks/tree.py lists.json
The JSON is the strict upper triangle in row order. For example,
[[[0,1],[1,2],[2,3]], [[0,2],[1,3]], [[0,2]]]
specifies the products starting at vertices 0, 1 and 2. The output gives
integral matrices for the consecutive maps, in left-to-right product order.
The prime is for this matrix witness. The arithmetic base is allowed to vary.
"""
from itertools import combinations, product
from math import isqrt
import json
import sys


def multiply(A, B):
    return tuple(tuple(a*x+b*y for x, y in zip(*B)) for a, b in A)


def profile(chain, p):
    """Compute every Smith pair directly from entries and determinants."""
    def val(t):
        v = 0
        while t % p == 0:
            v += 1
            t //= p
        return v

    pairs = []
    for i in range(len(chain)):
        M = ((1, 0), (0, 1))
        for T in chain[i:]:
            M = multiply(M, T)
            (a, b), (c, d) = M
            x = min(val(t) for t in (a, b, c, d) if t)
            pairs.append((x, val(a*d-b*c)-x))
    return tuple(pairs)


def witness(n, pairs):
    """Build a lattice chain from its root distances and common path lengths."""
    w = [[0]*n for _ in range(n)]
    H = [0]*n
    for (i, j), (x, y) in zip(combinations(range(n), 2), pairs, strict=True):
        if type(x) != int or type(y) != int or not 0 <= x <= y:
            raise ValueError(f'Invalid pair at {(i,j)}')
        if i == 0:
            H[j] = x+y
        if x+y != H[j]-H[i]:
            raise ValueError(f'Nonadditive sum at {(i,j)}')
        w[i][j] = w[j][i] = y-x
    for i, j, k in combinations(range(n), 3):
        a, b, c = sorted((w[i][j], w[i][k], w[j][k]))
        if a+b < c:
            raise ValueError(f'Triangle fails at {(i,j,k)}')
    for i, j, k, l in combinations(range(n), 4):
        sums = w[i][j]+w[k][l], w[i][k]+w[j][l], w[i][l]+w[j][k]
        if sums.count(max(sums)) == 1:
            raise ValueError(f'Four-point test fails at {(i,j,k,l)} with sums {sums}')

    p = max(2, n)
    while any(p % d == 0 for d in range(2, isqrt(p)+1)):
        p += 1
    h, digits = w[0], [0]
    for j in range(1, n):
        # Copy a longest common prefix and use a fresh digit if the path continues.
        depth, i = max(((h[i]+h[j]-w[i][j])//2, i) for i in range(j))
        digits.append(digits[i] % p**depth + (j*p**depth if depth < h[j] else 0))
    basis = [(p**((H[i]-h[i])//2), digits[i], p**h[i]) for i in range(n)]
    chain = []
    for (s, a, t), (u, b, v) in zip(basis, basis[1:]):
        # Invert s [[1,0],[a,t]] and multiply by u [[1,0],[b,v]].
        assert u % s == u*(b-a) % (s*t) == u*v % (s*t) == 0
        chain.append(((u//s, 0), (u*(b-a)//(s*t), u*v//(s*t))))
    assert profile(chain, p) == tuple(pairs)
    return p, chain


def show(rows):
    if not isinstance(rows, list) or any(not isinstance(r, list) or len(r) != len(rows)-i
                                        for i, r in enumerate(rows)):
        raise ValueError('Use the strict upper triangle in row order.')
    p, chain = witness(len(rows)+1, tuple(tuple(t) for row in rows for t in row))
    print('Prime', p, 'with matrices in product order')
    for A in chain:
        print(json.dumps(A))


def check():
    show([[(0,1),(1,2),(2,3)], [(0,2),(1,3)], [(0,2)]])
    try:
        show([[(0,1),(0,2),(1,2)], [(0,1),(0,2)], [(0,1)]])
    except ValueError as e:
        assert str(e).startswith('Four-point')
        print(e)
    else:
        raise AssertionError('Accepted the four-cycle')

    # Enumerate triangular column Hermite bases of indices 1, 3 and 9.
    bases = [((3**a, 0), (t, 3**b)) for a in range(3) for b in range(3-a)
             for t in range(3**b)]
    direct = {profile(chain, 3) for chain in product(bases, repeat=3)}
    tested = accepted = 0
    for steps in product(range(3), repeat=3):
        sums = [sum(steps[i:j]) for i, j in combinations(range(4), 2)]
        choices = [[(x, s-x) for x in range(s//2+1)] for s in sums]
        for pairs in product(*choices):
            tested += 1
            try:
                witness(4, pairs)
            except ValueError:
                assert pairs not in direct
            else:
                assert pairs in direct
                accepted += 1
    assert accepted == len(direct)
    print('Triangular chains at 3:', len(bases)**3)
    print('Additive profiles tested:', tested)
    print('Profiles realized by each method:', accepted)


if __name__ == '__main__':
    if len(sys.argv) == 1:
        check()
    elif len(sys.argv) == 2:
        try:
            with open(sys.argv[1], encoding='utf-8') as source:
                show(json.load(source))
        except (ValueError, TypeError, OSError) as e:
            sys.exit(str(e))
    else:
        sys.exit(__doc__)
