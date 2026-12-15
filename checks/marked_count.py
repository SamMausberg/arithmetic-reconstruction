"""Count odd covers with exact degree at the first r vertices of part one.

Input JSON: n, r, triples. Use zero-based vertex numbers in all three parts.
With no file, compare with complete enumeration and two closed formulas.
"""

from collections import Counter
from itertools import product
from math import factorial
from random import Random
import json
import sys


def count(n, r, triples):
    if not 0 <= r <= n:
        raise ValueError("Expected 0 <= r <= n")
    basis = [0] * (3 * n)
    free = 0
    lists = [[] for _ in range(r)]
    for i, j, k in sorted(set(map(tuple, triples))):
        if not all(0 <= v < n for v in (i, j, k)):
            raise ValueError("Triple outside the specified parts")
        column = (1 << i) | (1 << (n + j)) | (1 << (2 * n + k))
        if i < r:
            lists[i].append(column)
            continue
        while column:
            t = column.bit_length() - 1
            if basis[t] == 0:
                basis[t] = column
                break
            column ^= basis[t]
        else:
            free += 1

    if any(not lst for lst in lists):
        return 0

    def quotient(x):
        # A missing high pivot is retained and lower pivots must still be cleared.
        for t in reversed(range(len(basis))):
            if (x >> t) & 1:
                x ^= basis[t]
        return x

    target = quotient((1 << (3 * n)) - 1)
    choices = []
    for lst in lists:
        target ^= quotient(lst[0])
        choices.append(Counter(quotient(c ^ lst[0]) for c in lst))

    def table(block):
        states = {0: 1}
        for opts in block:
            new = Counter()
            for s, multiplicity in states.items():
                for delta, num in opts.items():
                    new[s ^ delta] += multiplicity * num
            states = new
        return states

    a = table(choices[::2])
    b = table(choices[1::2])
    return sum(num * b.get(target ^ s, 0) for s, num in a.items()) << free


def brute(n, r, triples):
    answer = 0
    for selected in range(1 << len(triples)):
        degrees = [0] * (3 * n)
        for pos, edge in enumerate(triples):
            if (selected >> pos) & 1:
                for part, v in enumerate(edge):
                    degrees[part * n + v] += 1
        if all(x == 1 for x in degrees[:r]) and all(x % 2 for x in degrees[r:]):
            answer += 1
    return answer


def test():
    edges = list(product(range(2), repeat=3))
    for mask in range(256):
        subset = [e for i, e in enumerate(edges) if mask >> i & 1]
        for r in range(3):
            assert count(2, r, subset) == brute(2, r, subset)
    print("768 complete checks on parts of size two")
    rng = Random(2511)
    edges = list(product(range(3), repeat=3))
    for _ in range(30):
        subset = rng.sample(edges, 11)
        for r in range(4):
            assert count(3, r, subset) == brute(3, r, subset)
    print("120 checks against subset enumeration on parts of size three")
    for n in range(1, 8):
        edges = list(product(range(n), repeat=3))
        assert count(n, 0, edges) == 1 << (n**3 - 3 * n + 2)
        assert count(n, n, edges) == factorial(n) ** 2
    print("Complete inputs through side seven agree with both endpoint formulas")
    # All unmarked incidence columns with at least one free first vertex
    # absorb every difference between options on a fixed marked vertex.
    n, r = 60, 59
    result = count(n, r, product(range(n), repeat=3))
    assert result == n ** (2 * r) << ((n - 1) ** 2)
    print(
        "Side 60 with 59 marks: one quotient state per step, exact count has",
        result.bit_length(),
        "bits",
    )


if __name__ == "__main__":
    if len(sys.argv) == 1:
        test()
    else:
        with open(sys.argv[1]) as stream:
            data = json.load(stream)
        result = count(data["n"], data["r"], data["triples"])
        if hasattr(sys, "set_int_max_str_digits"):
            sys.set_int_max_str_digits(0)
        print(result)
