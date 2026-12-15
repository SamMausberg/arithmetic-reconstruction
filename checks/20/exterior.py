"""Exact checks of the exterior rank criterion. Run with Python 3.8 or later.

The criterion concerns the algebraic closure of the coefficient field.
Matrix rank is unchanged by extending the field, but the minimum cost of
a diagonal completion with paid deletions can drop. The wheel below shows
this already over F_2. Finite enumerations are checks, not a proof.
"""

from itertools import combinations, permutations, product
from math import comb, prod
from random import Random


def sign(indices):
    inversions = sum(i > j for i, j in combinations(indices, 2))
    return (-1) ** inversions


def exterior(h, m, prime):
    """Sparse rows of the contraction map on degree r = n - m."""
    n = len(h)
    r = n - m
    assert 0 <= m <= n
    columns = {s: i for i, s in enumerate(combinations(range(n), r))}
    rows = []
    if r >= 2:
        for s in combinations(range(n), r - 2):
            free = [i for i in range(n) if i not in s]
            total = {}
            for i in free:
                row = {}
                for j in free:
                    if i == j or h[i][j] % prime == 0:
                        continue
                    # The alternating coordinate p_{ijS} uses sorted columns.
                    indices = (i, j) + s
                    k = columns[tuple(sorted(indices))]
                    row[k] = sign(indices) * h[i][j] % prime
                    total[k] = (total.get(k, 0) + row[k]) % prime
                if i != free[-1]:
                    rows.append(row)
            # Symmetry makes one row redundant for every S.
            assert not any(total.values())
    assert len(rows) == (m + 1) * comb(n, m + 2)
    assert len(columns) == comb(n, m)
    return rows, columns


def rank_mod(rows, prime):
    """Eliminate sparse rows over a prime field without changing the input."""
    pivots = {}
    for entries in rows:
        row = entries.copy()
        while row:
            i = min(row)
            a = row[i]
            if i not in pivots:
                inv = pow(a, -1, prime)
                pivots[i] = {j: inv * b % prime for j, b in row.items()}
                break
            for j, b in pivots[i].items():
                value = (row.get(j, 0) - a * b) % prime
                if value:
                    row[j] = value
                else:
                    row.pop(j, None)
    return len(pivots)


def binary_rank(rows):
    """Independent binary elimination. Each integer encodes one row."""
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def binary_minima(h):
    """Enumerate each diagonal 0/1 or pay one unit to omit that index."""
    n = len(h)
    masks = [sum(b << j for j, b in enumerate(row)) for row in h]
    ordinary = paid = n
    for choice in product((0, 1, None), repeat=n):
        keep = [i for i, d in enumerate(choice) if d is not None]
        mask = sum(1 << i for i in keep)
        rank = binary_rank((masks[i] & mask) ^ (choice[i] << i) for i in keep)
        paid = min(paid, n - len(keep) + rank)
        if len(keep) == n:
            ordinary = min(ordinary, rank)
    return ordinary, paid


def graph(n, edges):
    h = [[0] * n for _ in range(n)]
    for i, j in edges:
        h[i][j] = h[j][i] = 1
    return h


def exhaustive():
    print("All labelled binary off-diagonal arrays, m = 0,...,n-1")
    print("n  arrays  comparisons  exterior/paid differences  ordinary>paid")
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        arrays = 1 << len(pairs)
        differences = strict = 0
        for mask in range(arrays):
            h = graph(n, (e for k, e in enumerate(pairs) if mask >> k & 1))
            ordinary, paid = binary_minima(h)
            strict += ordinary > paid
            for m in range(n):
                rows, columns = exterior(h, m, 2)
                passes = rank_mod(rows, 2) < len(columns)
                # A paid solution over F_2 always implies a nonzero kernel.
                assert paid > m or passes
                differences += passes != (paid <= m)
        print(f"{n}  {arrays:6}  {n*arrays:11}  {differences:25}  {strict:13}")
        assert differences == 0  # Observed for these sizes only.


def examples():
    # P4 plus two edges. In the path block the first three rows and last
    # three columns always have determinant 1. Paying for vertex 1 leaves
    # three disjoint edges and an isolated vertex. The original cut between
    # even and odd vertices has determinant 1, bounding paid rank below by 4.
    boundary = graph(8, [(0, 1), (1, 2), (2, 3), (4, 5), (6, 7)])
    ordinary, paid = binary_minima(boundary)
    rows, columns = exterior(boundary, 4, 2)
    rank = rank_mod(rows, 2)
    assert (ordinary, paid, rank) == (5, 4, 58)
    print(f"P4 + 2K2 over F_2, ordinary {ordinary}, paid {paid}, "
          f"exterior rank {rank}/{len(columns)} at m=4")

    # Over F_4 = F_2[a]/(a^2+a+1), multiplication in the basis (1,a)
    # replaces 0, 1, a, a^2 by the following binary matrices (packed rows).
    wheel = graph(6, [(i, (i + 1) % 5) for i in range(5)] +
                     [(i, 5) for i in range(5)])
    ordinary, paid = binary_minima(wheel)
    rows, columns = exterior(wheel, 3, 2)
    rank = rank_mod(rows, 2)
    assert ordinary == paid == 4 and rank < len(columns)
    blocks = [(0, 0), (1, 2), (2, 3), (3, 1)]
    for i in range(6):
        wheel[i][i] = 2 if i < 5 else 3  # a on the rim, a^2 at the hub
    expanded = [sum(blocks[x][r] << (2*j) for j, x in enumerate(row))
                for row in wheel for r in range(2)]
    assert binary_rank(expanded) == 2 * 3
    print(f"Wheel over F_2, ordinary {ordinary}, paid {paid}, "
          f"exterior rank {rank}/{len(columns)} at m=3")
    print("The wheel has a rank-3 completion over F_4.")


def odd_components():
    # Each component has odd order, so every balanced cut is singular.
    # The ten-vertex example lies outside the m <= 4 theorem.
    for d, expected in [(3, (4, 4, 3, 64)), (5, (6, 6, 4, 252))]:
        n = 5 + d
        m = n // 2
        h = graph(n, [(i, (i + 1) % 5) for i in range(5)] +
                     [(5 + i, 5 + (i + 1) % d) for i in range(d)])
        cuts = []
        for left in combinations(range(n), m):
            right = [j for j in range(n) if j not in left]
            cuts.append(binary_rank(sum(h[i][j] << j for j in right)
                                    for i in left))
        ordinary, paid = binary_minima(h)
        rows, columns = exterior(h, m, 2)
        rank = rank_mod(rows, 2)
        assert (ordinary, paid, max(cuts), rank) == expected
        print(f"C5 + C{d} over F_2, paid {paid}, maximum cut rank {max(cuts)}/{m}, "
              f"exterior rank {rank}/{len(columns)} at m={m}")


def gram_vector(loadings, columns, prime):
    """Complementary signed minors give the top wedge of ker(L^T)."""
    n, m = len(loadings), len(loadings[0])
    terms = [(sign(p), p) for p in permutations(range(m))]
    vector = []
    for s in columns:
        t = tuple(i for i in range(n) if i not in s)
        det = sum(e * prod(loadings[i][j] for i, j in zip(t, p))
                  for e, p in terms)
        vector.append(sign(s + t) * det % prime)
    return vector


def modular():
    prime = 1009
    print("One unrestricted array and one Gram array per size over F_1009")
    print("n  m  rows  columns  unrestricted rank  Gram rank")
    for n, m in [(7, 3), (8, 4), (9, 4), (10, 4)]:
        rng = Random(n)
        h = [[0] * n for _ in range(n)]
        for i, j in combinations(range(n), 2):
            h[i][j] = h[j][i] = rng.randrange(prime)
        loadings = [[rng.randrange(prime) for _ in range(m)] for _ in range(n)]
        gram = [[sum(x*y for x, y in zip(u, v)) % prime for v in loadings]
                for u in loadings]
        rows, columns = exterior(h, m, prime)
        unrestricted = rank_mod(rows, prime)
        gram_rows, _ = exterior(gram, m, prime)
        gram_rank = rank_mod(gram_rows, prime)
        vector = gram_vector(loadings, columns, prime)
        assert any(vector)
        for row in gram_rows:
            assert sum(a * vector[i] for i, a in row.items()) % prime == 0
        assert unrestricted == len(columns) == gram_rank + 1
        print(f"{n:2} {m:2} {len(rows):5} {len(columns):8} "
              f"{unrestricted:18} {gram_rank:10}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable verification.")
    exhaustive()
    examples()
    odd_components()
    modular()
