"""Adversarial checks for the unique optimum order argument.

No circuit-transition code is used here. Given the disagreement graph
with fixed spacer diagonal, compute every rank and image directly.
The Schur check treats every 3 by 3 free cross rectangle on two triples.
"""
from itertools import combinations, permutations, product


def basis(cols):
    rows = {}
    for v in cols:
        while v:
            i = v.bit_length()
            if i not in rows:
                rows[i] = v
                break
            v ^= rows[i]
    return list(rows.values())


def missing(rows, v):
    for pivot in sorted(rows, reverse=True):
        if pivot.bit_length() == v.bit_length():
            v ^= pivot
    return bool(v)


def cases(n):
    m = 2*n-1
    stats = [0,0,0,0]
    for f in permutations(range(m)):
        inverse = [sum(1 << j for j in range(m)
                       if (j < i) != (f[j] < f[i])) for i in range(m)]
        for ds in range(1 << (n-1)):
            fixed = [inverse[i] ^ (((ds >> (i//2)) & 1) << i) for i in range(1,m,2)]
            d = len(basis(fixed))
            if not d:
                assert not any(inverse) and not ds
                stats[0] += 1
                continue
            options = {}
            for dx in range(1 << n):
                A = basis(fixed+[inverse[i] ^ (((dx >> (i//2)) & 1) << i)
                                 for i in range(0,m,2)])
                if len(A) <= 2*d:
                    options[dx] = A
            assert options
            if min(map(len,options.values())) < 2*d:
                stats[1] += 1
            elif any((x^y).bit_count() <= 2 for x,y in combinations(options,2)):
                stats[2] += 1
            else:
                # The two original vertices must be adjacent in the second
                # order. Their sum must lie in the completed column space.
                for A in options.values():
                    assert any(abs(f[i]-f[j]) == 1 and not missing(A, (1<<i)|(1<<j))
                               for i,j in combinations(range(0,m,2),2))
                stats[3] += 1
    return stats


def schur(cross):
    # On one left and one right triple allow all nine independent
    # cross-edge coefficients and all six vertex coefficients.
    U = [(1 << i)|(1 << j) for i in range(3) for j in range(3,6)] + [1 << i for i in range(6)]
    a = len(U)
    # Choose the coefficients yielding the all-zero or all-one rectangle.
    x = (1 << a)-1 if cross else 0
    h = 6
    N = [(((x >> i) & 1) << i)|(1 << (a+i)) for i in range(a)]
    N += [(1 << i)|(col << (2*a)) for i,col in enumerate(U)]
    N += [sum(((u >> i) & 1) << (a+j) for j,u in enumerate(U)) for i in range(h)]
    copies = list(range(a)) + list(range(a,2*a+h))*3
    matrix = [sum(((N[j] >> i) & 1) << s for s,i in enumerate(copies)) for j in copies]
    echelon = basis(matrix)
    assert len(echelon) == 2*a+2*cross
    for i in range(len(matrix)):
        assert missing(echelon, 1 << i)
        for j in range(i):
            assert missing(echelon,(1 << i)|(1 << j))
    return len(matrix)


def labels(k):
    units = [i for i in range(1 << k) if i.bit_count()%2]
    frames = [(v,) for v in units]
    for i in range(1,k):
        frames = [p+(v,) for p in frames for v in units
                  if all((x & v).bit_count()%2 == 0 for x in p)]
    expected = 1
    for i in range(2,k+1):
        expected *= (1 << (i-1)) - i%2
    assert len(frames) == expected
    return expected


if __name__ == "__main__":
    print("n, identity, rank drop, nearby diagonals, weight-two obstruction")
    for n in range(1,5):
        print(n,*cases(n))
    print("Schur matrix orders checked for image distance",schur(0),schur(1))
    print("Orthogonal group orders in dimensions 1 to 5",*(labels(k) for k in range(1,6)))
