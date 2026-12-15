"""Finite checks for the sparse restrictions and gate supports in Section 33."""
from itertools import combinations, product
from math import comb

def layers():
    total = 0
    for T in (2, 4, 8):
        for Q in (2, T):
            for M in (1, T // 2, T):
                table = {}
                for group, run, symbol in product(range(T*T//Q), range(T//M), range(Q)):
                    u, v = divmod(group*Q+symbol, T)
                    options = []
                    for alt in range(M):
                        j = run*M+alt
                        e = (j, j^u, j^v)
                        assert e not in table
                        table[e] = group, run, symbol, alt
                        options.append(e)
                    assert all(len(set(p)) == M for p in zip(*options))
                assert len(table) == T**3
                for (i, j, k), addr in table.items():
                    g, s = divmod((i^j)*T+(i^k), Q)
                    run, alt = divmod(i, M)
                    assert addr == (g, run, s, alt)
                total += len(table)
    return total

def clique_lists():
    # Two rows, two symbols and a shift in the four-element label group.
    # Omit arbitrary entries and try all permission assignments on those left.
    labels = list(product(range(2), repeat=2))
    words = [(0, 0), (1, 1)]
    count = 0
    for g, states, r in product(labels, product(range(3), repeat=4), (1, 2)):
        def shifted(x):
            return (x[0]^g[0], x[1]^g[1])
        active = {x for x, v in zip(labels,states) if v}
        present = {x for x, v in zip(labels,states) if v == 2}
        right = {shifted(x) for x in active}
        expected = any(sum((i, word[i]) in present for i in range(2)) >= r
                       for word in words)
        # All real cross edges except the four prescribed pairs are true.
        def accepts():
            for word, chosen in product(words, combinations(range(2),r)):
                left = {(i, word[i]) for i in chosen}
                targets = {shifted(x) for x in left}
                if not (left <= active and targets <= right):
                    continue
                if len({x[0] for x in targets}) != r:
                    continue
                if all(shifted(x) != y or x in present for x in left for y in targets):
                    return True
            return False
        assert expected == accepts()
        count += 1
    return count

def supports():
    q = 5
    checked = 0
    for s in range(q+1):
        for D in range(1 << q):
            missed = sum(all(not (D >> i & 1) for i in S)
                         for S in combinations(range(q),s))
            assert missed == comb(q-D.bit_count(),s)
            assert missed*comb(q,D.bit_count()) == comb(q,s)*comb(q-s,D.bit_count())
            checked += 1
    return checked

if __name__ == '__main__':
    print("Layer addresses decoded:", layers())
    print("Shifted clique tables, with missing entries:", clique_lists())
    print("Supports and sample sizes:", supports())

