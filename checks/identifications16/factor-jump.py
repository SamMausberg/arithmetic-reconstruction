"""Exact dimension checks for the two possible ranks of the full sample."""
from fractions import Fraction as F


def psd_rank(A):
    """Symmetric congruence elimination. Return None if indefinite."""
    assert all(row == list(col) for row,col in zip(A, zip(*A)))
    d = 0
    while A:
        x = A[0][0]
        if x < 0 or (x==0 and any(A[0])):
            return None
        if not x:
            A = [row[1:] for row in A[1:]]
        else:
            d += 1
            A = [[v-row[0]*u/x for v,u in zip(row[1:],A[0][1:])] for row in A[1:]]
    return d


def test(g,l):
    n,m = g*l,g+l-3
    c = F(2*g-1)
    M = [[(c if i//l == j//l else 0) - F(2) for j in range(n)] for i in range(n)]
    assert psd_rank(M) is None
    # Every deletion admits an m-factor model even at the smallest margin.
    for t in range(n):
        J = [i for i in range(n) if i != t]
        G = [[M[i][j] + ((l-1)*c if i==j and i//l==t//l else 0)
              for j in J] for i in J]
        assert psd_rank(G)==m
        assert all(G[a][a] < M[i][i] + (l-F(1,2))*c for a,i in enumerate(J))
    dims = []
    for ratio in (l-F(1,2), F(l), l+F(1,2)):
        s = ratio*c
        A = [[M[i][j] + (s if i==j else 0) for j in range(n)] for i in range(n)]
        assert psd_rank(A)==n
        # Correct k common group squares by c/(2k-1). The resulting
        # quotient has nullity one. The rank calculation uses only
        # the full matrix of observed pairings with corrected diagonals.
        k = 1 if l*c<s else 2
        d = F(l)*c/(2*k-1)
        assert d<s
        G = [[M[i][j] + (d if i==j and i//l<k else 0)
              for j in range(n)] for i in range(n)]
        rank = psd_rank(G)
        assert rank == (m+1 if k==1 else m+l)
        dims.append(rank)
    print(f"g={g}, l={l}, each deletion rank={m}, full ranks below/at/above threshold={dims}")


if __name__=="__main__":
    for g,l in [(2,2),(2,3),(2,5),(3,3),(3,4),(4,4)]:
        test(g,l)
