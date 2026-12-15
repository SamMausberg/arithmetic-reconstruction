#!/usr/bin/env python3
"""Exact spot checks for the formulas and coordinate choices in typical21.

The tangent examples are integral witnesses, reduced by unit pivots over the
integers. A separate exhaustive test uses modular ranks. The failed next-corank tests illustrate the codimension lemma.
Their universal upper bounds, the topological argument and the unbounded
family are proved in the text.
"""
from math import isqrt


def check(condition, message):
    if not condition:
        raise ValueError(message)


def exact_rank(rows):
    """Sparse integer elimination. Reject any pivot outside {1,-1}."""
    basis = {}
    for row in rows:
        row = {k: v for k, v in row.items() if v}
        while row:
            i = min(row)
            a = row[i]
            if i not in basis:
                check(abs(a) == 1, "nonunit pivot")
                basis[i] = {j: a * v for j, v in row.items()}
                break
            for j, v in basis[i].items():
                b = row.get(j, 0) - a * v
                if b:
                    row[j] = b
                else:
                    row.pop(j, None)
    return len(basis)


def check_observations():
    # One copy in coordinates (u,v;u,v) for the four basis vectors.
    e = ((1,0,0,0), (0,0,1,0), (0,1,0,1), (1,0,0,1))
    known = ((0,0,1,-1), (-1,0,0,1), (1,1,0,0), (1,-1,1,0))
    check(exact_rank(map(lambda v: dict(enumerate(v)), e)) == 4, "basis")
    for i, row in enumerate(known):
        x = tuple(sum(a * v[j] for a, v in zip(row, e)) for j in range(4))
        check(exact_rank([dict(enumerate(e[i])),dict(enumerate(x))]) == 2,
              "row span")
        for a,b,c,d in (e[i], x):
            check(((c,d)==(0,0), (a,b)==(0,0), (a,b)==(c,d),
                   (c,d)==(-b,a))[i], "wrong test plane")
    print("Verified the four test planes in the observed array.")


def tangent(t, h, s):
    # The three coordinate groups Y12,Y13,Y23, then two residual b-spaces.
    b = max(0, 2*s-3*t)
    d = (s-2*b)//3
    groups = [list(range(d)), list(range(d,2*d)), list(range(2*d,s-2*b))]
    left = []
    for i in range(3):
        block = [{j:1} for a in range(3) if a != i for j in groups[a]]
        for j in range(b):
            block.append({s-b*(2-k)+j:1 for k in range(2) if i in (k,2)})
        if len(block) < t:  # odd t and s=floor(3t/2)
            block.append({groups[i][0]:1})
        check(len(block) == t, "group size")
        left.append(block)
    check(exact_rank(sum(left, [])) == s, "kernel basis")
    big = [{i*s+j:a*c for i,a in u.items() for j,c in v.items()}
           for block in left for u in block for v in block]
    singles = [{(s-2*b+i)*s+(s-b+j):1} for i in range(b) for j in range(b)]
    singles = singles[:h] + [{0:1}]*max(h-b*b, 0)
    r0 = exact_rank(big)
    r1 = exact_rank(big + singles)
    check(r0 == s*s-b*b and r1 == min(s*s, r0+h), "tangent span")
    return r0, r1


def modular_rank(rows, prime):
    """Gaussian elimination over the prime field, rows dense lists."""
    pivots = {}
    for row in rows:
        v = row[:]
        for j in range(len(v)):
            if v[j] == 0:
                continue
            if j not in pivots:
                inv = pow(v[j], -1, prime)
                pivots[j] = [x * inv % prime for x in v]
                break
            b = v[j]
            v = [(x - b*y) % prime for x, y in zip(v, pivots[j])]
    return len(pivots)


def check_new_observations():
    """At t=h=3 test all 435 choices of two extra positions simultaneously.

    A nonzero reduced minor certifies a nonzero integer minor. A vanishing
    reduced minor alone makes no characteristic-zero claim.
    """
    from itertools import combinations
    from random import Random
    prime = 1000003
    rng = Random(104729)
    t = 3
    n, s = 4*t, 5
    left, right = [[[rng.randrange(prime) for _ in range(s)] for _ in range(n)]
                   for _ in range(2)]
    holes = [(i,j) for i in range(n) for j in range(n)
             if (i < 3*t and i//t == j//t) or i == j]
    check(len(holes) == 30, "pattern")
    terms = [[x*y % prime for x in left[i] for y in right[j]]
             for i,j in holes]
    tested = 0
    for first, second in combinations(range(len(holes)), 2):
        kept = [row for i,row in enumerate(terms) if i != first and i != second]
        check(modular_rank(kept, prime) == s*s, "two more observations")
        tested += 1
    check(tested == 435, "pair count")
    check(modular_rank(terms[:-3], prime) == 24, "three singletons")
    print("t=h=3, b=1: all 435 pairs leave rank 25 modulo 1000003.")
    print("Prescribing all three singletons leaves rank 24 modulo 1000003.")


def main():
    check_observations()
    check_new_observations()
    print("t h | first rank last rank | tangent without/with singletons, target | next tangent, target")
    for t,h in [(1,0),(1,1),(2,2),(3,0),(3,3),(4,4),(9,1),(9,9),
                (16,16),(25,3),(25,25),(49,49)]:
        n = 3*t+h
        s = (3*t+isqrt(h))//2
        r0, r1 = tangent(t,h,s)
        check(r1 == s*s, "failure at predicted maximum corank")
        if s+1 <= 2*t:
            nxt = tangent(t,h,s+1)[1]
        else:
            nxt = 3*t*t+h
        check(nxt < (s+1)**2, "unexpected next corank")
        print(t,h,"|",n-s,n-(3*t)//2,"|",r0,r1,s*s,"|",nxt,(s+1)**2)
    for m in range(1,1001):
        t = (2*m-1)**2
        check((3*t+isqrt(t))//2-(3*t)//2+1 == m+1, "rank count")
    print("Verified m+1 typical ranks from the formula for m=1,...,1000.")


if __name__ == "__main__":
    main()
