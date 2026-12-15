"""Independent finite check of reconstruction for arbitrary downsets.

There are three labels in total. Original and test spaces range over all
subspaces of the binary plane, with the span of each original list used
for its own ambient space. The added labels are the last three minus m.
Run with Python 3 and the standard library.
"""

from itertools import combinations, permutations, product


# Encode binary vectors as integers with the low bit first.
ZERO = frozenset([0])
PLANE = frozenset(range(4))
SPACES = (ZERO,) + tuple(frozenset([0, i]) for i in (1, 2, 3)) + (PLANE,)
# GL(2,2) acts as every permutation of the three nonzero vectors.
AUTOMORPHISMS = [(0,) + p for p in permutations((1, 2, 3))]
ALL = 0b111


def dim(space):
    return len(space).bit_length() - 1


def span(spaces):
    current = ZERO
    for space in spaces:
        current = frozenset(a ^ b for a in current for b in space)
    return current


def normalized_families():
    """Subsets of labels are bit masks. The full triple forces all pairs."""
    pairs = (0b011, 0b101, 0b110)
    for size in range(4):
        for chosen in combinations(pairs, size):
            yield {0, 1, 2, 4}.union(chosen)
    yield set(range(8))


def permitted(test, family):
    for mask in family:
        selected = [space for i, space in enumerate(test) if mask & (1 << i)]
        if dim(span(selected)) != sum(map(dim, selected)):
            return False
    return True


def class_of(spaces):
    """The same linear isomorphism must carry every label."""
    return min(tuple(tuple(sorted(g[x] for x in space)) for space in spaces)
               for g in AUTOMORPHISMS)


def surviving_class(original, deletions):
    current = span(original)
    while True:
        new = current
        for mask in deletions:
            new = new & span(space & current for i, space in enumerate(original)
                             if not mask & (1 << i))
        if current == new:
            return class_of(tuple(space & current for space in original))
        current = new


def tensor(x, y):
    """Four bits encoding x times each coordinate of y."""
    return x * (y & 1) | ((x * (y >> 1)) << 2)


def rank(vectors):
    pivots = {}
    for x in vectors:
        while x:
            lead = x.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = x
                break
            x ^= pivots[lead]
    return len(pivots)


def nullity(padded, test):
    total = sum(dim(a) * dim(b) for a, b in zip(padded, test))
    return total - rank(tensor(x, y) for a, b in zip(padded, test)
                        for x in a for y in b)


def main():
    tests = list(product(SPACES, repeat=3))
    families = [(f, [j for j, b in enumerate(tests) if permitted(b, f)])
                for f in normalized_families()]
    comparisons = 0
    absent = 0
    for m in (1, 2, 3):
        originals = list(product(SPACES, repeat=m))
        added = ALL ^ ((1 << m) - 1)
        table = {}
        for a in originals:
            padded = a + (span(a),) * (3 - m)
            table[a] = tuple(nullity(padded, b) for b in tests)
        checked = 0
        for f, indices in families:
            absent += added not in f
            deletions = {0} | {j for j in range(1 << m) if (j | added) in f}
            expected = {a: surviving_class(a, deletions) for a in originals}
            observed = {a: tuple(table[a][j] for j in indices) for a in originals}
            for a, c in combinations(originals, 2):
                if (expected[a] == expected[c]) != (observed[a] == observed[c]):
                    raise AssertionError((m, f, deletions, a, c))
                checked += 1
        print(m, "original labels,", len(families), "families,", checked, "comparisons")
        comparisons += checked
    print("Verified", comparisons, "comparisons across", 3 * len(families),
          "cases, including", absent, "with the added set absent")


if __name__ == "__main__":
    main()
