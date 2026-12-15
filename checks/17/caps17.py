"""Independent support test for capped real projections, in rank at most two.

Use the zero column and e1, e2, e1+e2, with caps in sixths. Group weights
of parallel columns. With three directions of positive total squared weights
a,b,c, Cauchy-Binet assigns pair probabilities proportional to ab,ac,bc.
Thus the three group leverages can be any h_i in (0,1) with sum 2, by
taking group weights proportional to 1/(1-h_i). With one or two directions
each group leverage must be one. Within a group split in proportion to caps.
"""
from itertools import combinations, combinations_with_replacement, product


def feasible(groups):
    # groups gives the cap totals on the nonzero directions, in sixths.
    if len(groups) < 3:
        return all(u >= 6 for u in groups)
    m = [min(6, u) for u in groups]
    total = sum(m)
    if total < 12 or (total == 12 and max(m) == 6):
        return False
    # Target h_i = 2*m_i/total. Check the leverage inequalities exactly
    # with weights proportional to 1/(total-2*m_i), clearing denominators.
    den = [total-2*x for x in m]
    w = [den[i-1]*den[i-2] for i in range(3)]
    assert min(w) > 0
    det = sum(x*y for x, y in combinations(w, 2))
    for x, u in zip(w, groups):
        assert 6*x*(sum(w)-x) <= u*det
    return True


def check(A):
    E = frozenset(range(len(A)))
    sets = [frozenset(S) for k in range(len(E)+1) for S in combinations(E, k)]
    rank, score, supports = {}, {}, set()
    for S in sets:
        groups = {}
        for i in S:
            g, u = A[i]
            if g:
                groups[g] = groups.get(g, 0) + u
        rank[S] = min(2, len(groups))
        score[S] = sum(A[i][1] for i in S) - 6*rank[S]
        if feasible(list(groups.values())):
            supports.add(S)
    P = frozenset.union(*supports)
    best = max(score.values())
    ties = {S for S in sets if score[S] == best}
    L = frozenset.intersection(*ties)
    predicted = set(L)
    for D in sets:
        if D and not (D & L) and score[D] == 0:
            if all(score[S] < 0 for S in sets if S and S < D):
                predicted.update(D)
    assert P in supports and P in ties and P == predicted
    splits = all(rank[S] + rank[E-S] == rank[E] for S in ties)
    assert (P == E) == (E in ties and splits)
    return P == E, E in ties and P != E


if __name__ == '__main__':
    kinds = list(product(range(4), (2, 3, 4, 6)))
    cases = [check(A) for n in range(1, 5)
             for A in combinations_with_replacement(kinds, n)]
    positive, obstructed = map(sum, zip(*cases))
    assert positive and obstructed
    print(len(cases), 'lists,', positive, 'with full support,', obstructed,
          'with the full set optimal but full support impossible')
