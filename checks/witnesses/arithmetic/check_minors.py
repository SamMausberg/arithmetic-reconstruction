"""Checks the two-by-two minor strengthening of the numerical obstruction."""
from check_bridge import prefix
from check_four import Field, saturate
from random import Random

def minor(p, tau, d):
    n = len(tau)
    assert len(d) == n
    inf = 10*(1+d[-1])
    def m(k,i,l,j):
        return sum(max(0,tau[b]-d[a]) for a,b in zip(
            (q for q in range(n) if q!=l and q!=j),
            (q for q in range(n) if q!=k and q!=i)))
    D = [[0]*n for _ in range(n)]
    D[0][1:] = [inf]*(n-1)
    diag = [d[0]]
    for i in range(1,n):
        diag.append(tau[i]+max(p*(d[l]-D[k][l])-tau[k] for k in range(i) for l in range(i)))
        for j in range(i+1,n):
            def score(k,l):
                A = min(m(k,i,l,j),D[k][j]+D[i][l])
                return min(tau[i]-tau[k]+p*(d[l]-D[k][l]),
                            (p*(d[j]+d[l]-A)+tau[i]-tau[k])//(p+1))
            D[i][j] = max(sum(max(0,tau[r+1]-d[r]) for r in range(i,j)),
                          d[j]-max(score(k,l) for k in range(i) for l in range(j)))
    return diag, D

def test():
    d = (2,3,5,10,21)
    tau = (2,2,4,5,5)
    assert prefix(2,tau,d)[0][-1]==21
    diag,D = minor(2,tau,d)
    assert diag[-1]==20
    print("rank five",tau,d,"old",21,"new",diag[-1], flush=True)
    rng = Random(22092026)
    for p in (2, 3, 5):
        k = Field(p)
        count = improved = 0
        for n in range(4, 9):
            for _ in range(450):
                d = tuple(sorted(rng.randint(0, 7) for _ in range(n-1)))
                d = d+(p*d[-1]+rng.randrange(1, 6),)
                F = [[] for _ in d]
                for i in range(n):
                    for j in range(n):
                        e = max(0, d[j]-p*d[i]) + rng.randrange(5)
                        if rng.randrange(3):
                            F[i].append((j, e, rng.randrange(1, k.q)))
                        if rng.randrange(6) == 0:
                            F[i].append((j, e+1, rng.randrange(1, k.q)))
                tau = saturate(k, F, d, d[-1]+1)
                diagonal, s = prefix(p, tau, d)
                assert tuple(diagonal) == d, (p, tau, d, s, F)
                diag,D = minor(p,tau,d)
                assert all(x<=y for x,y in zip(d,diag)),(p,tau,d,D,diag,F)
                bound = tau[-1]+max(p*s[i][n-2]-tau[i] for i in range(n-1))
                assert diag[-1]<=bound
                improved += int(diag[-1]<bound)
                count += 1
        print("minor inequalities", p, count, "stronger final than recurrence", improved, flush=True)

if __name__=='__main__':
    test()
