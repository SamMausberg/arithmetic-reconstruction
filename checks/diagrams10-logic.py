"""Finite checks of the support, odd-cut and local incidence arguments."""
from itertools import product


def inverse_support(p, d, n):
    m = d*n + 1
    w = [pow(d, -1, p)] * m
    for i in range(1, m, d):
        w[i] = (w[i] - 1) % p
    assert len(set((d*i) % m for i in range(m))) == m
    assert [sum(w[i-j] for j in range(d)) % p for i in range(m)] == [1] + [0]*(m-1)
    return m, sum(x != 0 for x in w)


def equality_gadget():
    # Nonzero binary vectors represent points and nonzero rows lines.
    labels = range(1, 8)
    incident = {(p, l) for p in labels for l in labels if (p & l).bit_count() % 2 == 0}
    for p, q in product(range(8), repeat=2):
        # Label zero encodes a missing endpoint.
        solutions = [(l, k, z) for l, k, z in product(labels, repeat=3)
                     if (z, l) in incident and (z, k) not in incident
                     and all(not x or ((x, l) in incident and (x, k) in incident) for x in (p, q))]
        assert bool(solutions) == (p == q or not p or not q)
    print("Fano equality gadget, present or absent endpoints", 64)


def odd_cut(n):
    # Edges (i,j) correspond to triples (i,i,j). A monochromatic-edge
    # matching or exact cover would have to pair every cut vertex.
    count = 0
    for bits in range(1 << (2*n)):
        if bits.bit_count() % 2 == 0:
            continue
        left = sum((bits >> i) & 1 for i in range(n))
        right = sum((bits >> (i+n)) & 1 for i in range(n))
        assert left != right
        count += 1
    return count


if __name__ == '__main__':
    for p in [2, 3, 5, 7]:
        for d in sorted({p+1, 3 if p == 2 else 2}):
            for n in range(1, 33):
                m, weight = inverse_support(p, d, n)
                assert weight >= m-n
            print("prime", p, "degree", d, "largest dimension", m, "support", weight)
    equality_gadget()
    print("Odd two-colour cuts, sizes one to seven",sum(odd_cut(n) for n in range(1, 8)))
