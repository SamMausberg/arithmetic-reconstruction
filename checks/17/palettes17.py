"""Finite checks for the relabelled tables in Fifteen answers at every question.

Each matrix is a tuple of five row masks. Bit j of row i is one exactly
when colours (i,j) are allowed. The pin arrays use zero-based indices
into the lexicographically sorted set of distinct such tuples.
Run with Python 3.9+ and assertions enabled. No input files are required.
"""
from itertools import combinations, permutations, product
from math import comb

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

Q = range(5)
PERMS = tuple(permutations(Q))


def allowed(d, i, j):
    if d == 4:
        return i != j
    # A = {0,1}, D = {2,3,4}
    in_g = (i < 2) != (j < 2) or (i >= 2 and i == j)
    return in_g if d == 3 else not in_g


def matrices(d):
    return sorted({
        tuple(sum(1 << j for j in Q if allowed(d, p[i], r[j])) for i in Q)
        for p in PERMS for r in PERMS
    })


def regularity(d, tables):
    for m in tables:
        assert all(bin(row).count("1") == d for row in m)
        assert all(sum((row >> j) & 1 for row in m) == d for j in Q)
    # All distinct relabellings occur equally often, by the group action.
    conditioned = [m for m in tables if m[0] & 1]
    n = len(conditioned)
    for i, j in product(Q, repeat=2):
        rejected = sum((m[i] >> j) & 1 == 0 for m in conditioned)
        factor = 3 if i and j else 4 if i or j else 0
        assert rejected * 16 == n * (5-d) * factor
    print(f"Degree {d}, {len(tables)} matrices, {n} permitting (0,0)")
    # Every list of size 1 through d is an intersection of available rows.
    for a in range(1, d+1):
        for subset in combinations(Q, a):
            mask = sum(1 << x for x in subset)
            filters = {m[0] for m in tables if (m[0] & mask) == mask}
            assert len(filters) == comb(5-a, d-a)
            total = 31
            for row in filters:
                total &= row
            assert total == mask
    for arity in range(2, min(d, 3)+1):
        full = (1 << arity)-1
        patterns = {(m[0] & full, m[1] & full) for m in tables}
        assert (full, full) in patterns
        for i, j in product(range(2), range(arity)):
            assert tuple(full ^ ((i == h) << j) for h in range(2)) in patterns
        if arity == 2:
            assert (1, 2) in patterns and (2, 1) in patterns
        print(f"  {len(patterns)} distinct 2 by {arity} restrictions, all required patterns present")


def clauses(d, tables):
    arity = min(d, 3)
    roles = [(r, k) for k in range(arity) for r in range(k+1)]
    active = (1 << arity)-1
    gadgets = {(m[0] & active, m[1] & active): m for m in tables}
    # Decode all left copy patterns against a variable's right hub.
    eq = next(m for m in tables if m[0] & 3 == 1 and m[1] & 3 == 2)
    for bits in product(range(2), repeat=len(roles)):
        hubs = [a for a in (0,1) if all(eq[b] & (1 << a) for b in bits)]
        assert hubs == ([bits[0]] if len(set(bits)) == 1 else [])

    # Three variables. All signed literal sequences, with repetitions.
    cases = 0
    for names in product(range(3), repeat=arity):
        for signs in product(range(2), repeat=arity):
            edges = {}
            for i in range(3):
                for r, k in roles:
                    masks = [active, active]
                    if i == names[r]:
                        bad_value = int(r < k) ^ signs[r]
                        masks[bad_value] ^= 1 << k
                    edges[i, r, k] = gadgets[tuple(masks)]
            for assignment in product(range(2), repeat=3):
                remaining = active
                for (i, r, k), edge in edges.items():
                    remaining &= edge[assignment[i]]
                true = [r for r in range(arity) if assignment[names[r]] ^ signs[r]]
                assert remaining == (1 << true[0] if true else 0)
                if true:
                    early = (r for r in range(arity-1) if assignment[names[r]] ^ signs[r])
                    assert next(early, arity-1) == true[0]
                cases += 1
    print(f"  {cases} signed clauses with assignments, including repeated literals")


def pins(d, tables):
    # Enumerate left assignments. At each node intersect the available
    # right masks. An empty mask rules out all extensions of this prefix.
    rows = [[tables[int(index)] for index in row.split()]
            for row in PINS[d].strip().splitlines()]
    n = len(rows)
    assert n >= 5 and all(len(row) == n for row in rows)
    assert all(m[0] & 1 for row in rows for m in row)
    visited = 0
    solutions = []

    def extend(prefix, domains):
        nonlocal visited
        visited += 1
        if len(prefix) == n:
            solutions.append((prefix, domains))
            return
        for x in Q:
            smaller = tuple(a & m[x] for a, m in zip(domains, rows[len(prefix)]))
            if all(smaller):
                extend(prefix+(x,), smaller)

    extend((), (31,)*n)
    assert solutions == [((0,)*n, (1,)*n)]
    print(f"  Unique {n} by {n} pin array, {visited} feasible left prefixes including empty")


PINS = {
    2: """
 47 229 384 389 228  57
410 231   6  61 375  90
184  17 389 193 190  19
227 203  84  59 384 113
373 184 412 389  39 370
 24  43  38  15 116 368
""",
    3: """
428  33 474  15 479  53  39 453 170
442  58 164  36 312 107 279 293  76
279 250  10 441 309 310  65 106 277
340 143  20 343 128 260  39 126  35
256 262 123 328 337 299   1 129  87
 93  73 265   0  20 476   0 469  87
347  85 159  47   1 175 297 150 344
 35  77 277 351  39 292 129 277 455
133 296 256 308 447   6 348  79 271
""",
    4: """
 88  60  33  34  59  14  24  13  83  12  79  90  36  70  18   6  24  47
 42  14   3  68  76  18  31  31  12   1   8   3  35  30  26  57  51  78
 85  91  16  15  13   0  75  57  24  32  86  78  58  74  52  56  75  60
 18   7  44  83  44  92  16   0  18  19  71  91   5  37  63   4  92  62
  0  79  63  65  49  26  52  36  12  35  40  20  72  47  13  88  69  66
 59  52  22  76  68  39  79   6  38  57  34  63  40  23  68  27  75  90
 71  28  53  84  29  57  31  76  44   4  51  88  60  60  16  92  35  58
 62  14  23  46  62  56  58  26  94  34  32  95   9  41  52  41  15  44
 62  50  10  39  64  86  93  90  83  67  82  60  17  72  13  39  17   2
 78  38  50  36  76  41  19  68  75  69   0  31  14  42  42  31  25  84
 36  19  89  16  10  88  27   6  31  47  80  69  60  33  25  80  40   5
 33  87  37  18  56  18  69  54  48   2  34  59  19  39  83   2  75  32
 86  12  85  76  46   4   5  63  24  80  87  50  70  18  65  73  75  47
 86  43  37  24  33  75  93  52  54  35  91  23  76  35  78   2  44   5
 86  18  71  65  58  80  31  43  67  40  95  10   8  88  77  85  24  72
 92  90  55  76   0  18  48  72   8   4  32  51   3  15  35  65   7  55
  8  73  67  26  87   2  51  63  23  40   3  20  54  69  33  12  77  46
 59  94   5  21  69  24  81  92  78  65   3  60  33  47  16  65  16  51
""",
}

if __name__ == "__main__":
    for degree in (2,3,4):
        orbit = matrices(degree)
        regularity(degree, orbit)
        clauses(degree, orbit)
        pins(degree, orbit)
