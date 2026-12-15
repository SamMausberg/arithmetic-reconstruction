"""Exact checks of the grouped real equality criterion.

No packages or floating point operations. Recover the groups and relative
scales from shuffled covariances. Compare the reciprocal threshold with
positive definiteness of independently assembled principal test matrices.
Check actual Gram completions and strict noise at every deletion.
"""
from fractions import Fraction as F
from itertools import combinations
from random import Random


def principal(A, idx):
    return [[A[i][j] for j in idx] for i in idx]


def determinant(A):
    if not A:
        return F(1)
    return sum((-1)**i * x * determinant([r[:i]+r[i+1:] for r in A[1:]])
               for i,x in enumerate(A[0]))


def psd_rank(A):
    """Eliminate by symmetric congruence. None denotes failure of PSD."""
    n = len(A)
    assert all(A[i][j] == A[j][i] for i in range(n) for j in range(n))
    r = 0
    while A:
        d = A[0][0]
        if d < 0 or (not d and any(A[0])):
            return None
        if d:
            r += 1
            A = [[x-u*v/d for x,v in zip(row[1:], A[0][1:])]
                 for row in A[1:] for u in (row[0],)]
        else:
            A = [row[1:] for row in A[1:]]
    return r


def gamma(A):
    """Minus one over the corresponding inverse diagonal."""
    det = determinant(A)
    assert det < 0
    out = []
    for i in range(len(A)):
        B = principal(A, [j for j in range(len(A)) if j != i])
        assert psd_rank(B) == len(B)
        out.append(-det/determinant(B))
    return out


def ratio(M, i, j):
    if i == j:
        return F(1)
    cols = [k for k in range(len(M)) if k not in (i,j)]
    q = next((M[i][k]/M[j][k] for k in cols if M[j][k]), None)
    return q if q and all(M[i][k] == q*M[j][k] for k in cols) else None


def recover(M):
    unclassified, groups, scale = set(range(len(M))), [], {}
    while unclassified:
        i = min(unclassified)
        group = [j for j in sorted(unclassified) if ratio(M,j,i)]
        for j in group:
            scale[j] = ratio(M,j,i)
        unclassified.difference_update(group)
        groups.append(group)
    label = {j:i for i,G in enumerate(groups) for j in G}
    def entry(i,j):
        return M[i][j]/(scale[i]*scale[j])
    A = [[entry(G[0],H[1]) for H in groups] for G in groups]
    for i,j in combinations(range(len(M)),2):
        assert entry(i,j) == A[label[i]][label[j]]
    s = {j:entry(j,j)-A[label[j]][label[j]] for j in range(len(M))}
    assert all(t > 0 for t in s.values())
    return groups, label, scale, A, s


def test_case(ell, mode):
    # Distinct quotient diagonals and unequal within-group slacks.
    Q = [[F(x) for x in row] for row in ((5,-2,-3),(-2,4,-3),(-3,-3,6))]
    assert determinant(Q) == -21
    g = len(Q)
    m = g + ell - 3
    assert g*ell == (m+3)**2//4
    params = {
        3: [[F(2,3), F(1,3), F(1,4)], [F(3,5), F(1,4), F(1,7)],
            [F(4,9), F(2,5), F(1,6)]],
        4: [[F(1,2), F(1,3), F(1,6), F(1,8)], [F(1,4), F(1,3), F(1,5), F(1,11)],
            [F(3,8), F(2,7), F(1,9), F(1,10)]]
    }[ell]
    params[0][0] += F(mode,50)
    G = gamma(Q)
    indices = [(a,j) for a in range(g) for j in range(ell)]
    rng = Random(163 + 100*ell)
    rng.shuffle(indices)
    scales = {p:(-1)**i * F(i+2,1+i%4) for i,p in enumerate(indices)}
    M = [[scales[a,i]*scales[b,j]*(Q[a][b] + (G[a]/params[a][i] if (a,i)==(b,j) else 0))
          for b,j in indices] for a,i in indices]
    assert psd_rank(M) == len(M)
    groups, label, t, A, s = recover(M)
    assert len(groups) == g and all(len(C) == ell for C in groups)
    gam = gamma(A)
    for a,C in enumerate(groups):
        assert len({indices[i][0] for i in C}) == 1
        for j in C:
            i,h = indices[j]
            assert gam[a]/s[j] == params[i][h]
    stats = [0,0,0]
    for omitted in range(len(M)):
        a = label[omitted]
        survivors = [j for j in groups[a] if j != omitted]
        cost = sum(gam[a]/s[j] for j in survivors)
        stats[(cost >= 1)+(cost > 1)] += 1
        # Direct determinant test. The ordinary groups each use a
        # representative at the exact repeated diagonal. The exceptional
        # group is put at the variance limit before taking a Schur complement.
        test = [C[0] for b,C in enumerate(groups) if b != a] + survivors
        T = [[A[label[i]][label[j]] + (s[i] if i == j and i in survivors else 0)
              for j in test] for i in test]
        assert (psd_rank(T)==len(test)) == (cost<1)
        assert (psd_rank(T)==len(test)-1) == (cost==1)
        assert (psd_rank(T) is None) == (cost>1)
        if ell == 3:
            i,j = survivors
            # The two residuals live on a line. Cauchy is equality.
            assert (min(s[i],s[j]) > gam[a] and
                    (s[i]-gam[a])*(s[j]-gam[a]) > gam[a]**2) == (cost<1)
        kept = [i for i in range(len(M)) if i != omitted]
        Ds = [{j:cost*s[j] for j in survivors}]
        if cost < 1:
            p = {j:gam[a]/s[j] + (1-cost)*F(k+1,sum(range(1,ell)))
                 for k,j in enumerate(survivors)}
            assert sum(p.values()) == 1
            Ds.append({j:gam[a]/p[j] for j in survivors})
        for D in Ds:
            H = [[t[i]*t[j]*(A[label[i]][label[j]] + (D.get(i,0) if i==j else 0))
                  for j in kept] for i in kept]
            assert psd_rank(H) == m
            for u,i in enumerate(kept):
                for v,j in enumerate(kept):
                    if i != j:
                        assert H[u][v] == M[i][j]
                d = M[i][i]-H[u][u]
                assert (d > 0) == (i not in survivors or cost<1)
                assert (d == 0) == (i in survivors and cost==1)
            if cost < 1:
                assert all(D[j] < s[j] for j in survivors)
    assert stats == [g*ell-(mode>=0), int(mode==0), int(mode>0)]
    print(f"g={g}, l={ell}, m={m}, critical sum={1+F(mode,50)}:"
          f" strict={stats[0]}, boundary={stats[1]}, failed={stats[2]}")


if __name__ == '__main__':
    for ell in (3,4):
        for mode in (-1,0,1):
            test_case(ell,mode)
    print("Exact groups, rescalings, SPD, margins, residual ranks and Gram checks passed.")
