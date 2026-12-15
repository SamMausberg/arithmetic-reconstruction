"""Finite checks for the revised arguments in FB, LF, Mo and Q."""
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

def fano():
    f = run_path(str(Path(__file__).resolve().parents[1]/"23/fano23.py"))
    H, B, Q, D = (f[key] for key in ("H", "B", "Q", "D"))
    matmul, det, mul = (f[key] for key in ("product", "determinant", "mul"))
    pi = [[1,2,0,3],[3,0,1,0],[0,1,1,2],[2,0,3,0]]
    u, v = [2,0,1,0], [2,0,3,1]
    assert matmul(pi, pi) == pi
    assert matmul(pi, [[x] for x in u]) == [[x] for x in u]
    assert matmul([v],pi) == [[0]*4]
    assert det([r[:2] for r in pi[:2]]) and not any(
        det([[pi[i][j] for i in I] for j in J])
        for I in combinations(range(4),3) for J in combinations(range(4),3))
    for t in range(2):
        projection = [[pi[i][j]^mul[t][mul[u[i]][v[j]]] for j in range(4)] for i in range(4)]
        R = matmul(matmul(H,projection),list(zip(*H)))
        P = [[mul[b][r] for b,r in zip(bs,rs)] for bs,rs in zip(B,R)]
        S = [r[:6] for r in P[:6]]
        assert det(S) == 1
        U = [[S[i][j] for i in (0,1,3)] for j in (0,1,3)]
        assert (det(U) != 0) if t else not any(map(any,U))
    q = [int(j.bit_count() >= 2) for j in range(1,8)]
    assert all(B[i][j] or Q[i][j] == q[i]*q[j] for i in range(7) for j in range(7))
    assert [sum(r)%2 for r in D] == [0]*6+[1] and D == list(map(list,zip(*D)))
    assert [r[:6] for r in D[:6]] == [[int(i==j and q[i]) for i in range(6)] for j in range(6)]
    print("FB: both projection specializations, the transformed D and the rank-one completion passed.")

def decoder():
    values = {}
    for a,b,c,d in product((0,1), repeat=4):
        key = ((a+c+2*d)%4,(b+2*c+d)%4)
        assert values.setdefault(key,c^d) == c^d
    assert len(values) < 16
    print("LF: all 16 inputs of the two-basis counterexample passed.")

def groups():
    for k in range(5,12):
        n, h = 2**k-1,k-3
        q,r = divmod(n,k)
        offsets = []
        for j in range(q):
            offsets.extend([1<<i for i in range(h)]+[0]*(3+int(j<r)))
        assert len(offsets)==n and q>r
        # All possible windows and every possible Gray-code boundary bit.
        for start in range(n):
            front = offsets[start:start+k]
            back = offsets[:k-len(front)]
            for change in ([0] if not back else [1<<i for i in range(h+1)]):
                useful = [x for x in front+back if x and x!=change]
                assert len(set(useful)) == len(useful) >= k-4
        # Short final groups are subgroups of a full window.
    from itertools import permutations
    def det(M):
        return sum((-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
                   * M[p[0]]*M[3+p[1]]*M[6+p[2]] for p in permutations(range(3)))
    assert max(abs(det(M)) for M in product((0,1),repeat=9))==2
    print("Q: all windows at 5 <= k <= 11, all boundary bits and 512 three-square binary minors passed.")

def support():
    # For d=3, k=2, the missing four points must span an affine plane
    # exactly when the 12-point complement carries two independent relations.
    import numpy as np
    from math import prod
    cube = list(product((0,1), repeat=4))
    deg2 = np.array([[prod(x[i] for i in S) for d in range(3)
                      for S in combinations(range(4),d)] for x in cube],dtype=float)
    aff = np.array([[1,*x] for x in cube],dtype=float)
    count=0
    for missing in combinations(range(16),4):
        keep = sorted(set(range(16))-set(missing))
        plane = np.linalg.matrix_rank(aff[list(missing)]) == 3
        two = np.linalg.matrix_rank(deg2[keep]) == 10
        assert two == plane
        count += plane
    print("Mo: all 1820 four-point deletions for d=3 agreed by numerical ranks,",count,"gave two relations.")

if __name__ == "__main__":
    fano()
    decoder()
    groups()
    support()
