"""Finite checks for a simplex of lower lines. Standard library only."""
from itertools import combinations, product
from random import Random

def rank(columns, p):
    pivots = {}
    for v in columns:
        u = list(v)
        for j in range(len(u)):
            if u[j] % p:
                if j in pivots:
                    u = [(a-u[j]*b) % p for a,b in zip(u,pivots[j])]
                else:
                    pivots[j] = [a*pow(u[j],-1,p)%p for a in u]
                    break
    return len(pivots)

def check(d,p):
    n,m = 2*d-1,2*d
    rng = Random(710*d+p)
    edges = list(combinations(range(m),2))
    g = lambda i: i//2
    ones = [[int(g(i)==h) for h in range(1,d)] for i in range(m)]
    def lower(v,i): return [v[0]*a+v[h+1]*b for h,(a,b) in enumerate(zip(ones[i],P[i]))]
    def flow(edge,vector):
        i,j=edge
        return [c*((t==i)-(t==j)) for t in range(m) for c in vector]
    def null_lines():
        # Normals of U_i, with x_0,...,x_{d-1} followed by the output coordinates.
        return [[[-ones[i][h]]+[-P[i][h]*(l==h) for l in range(d-1)]
                      +[int(l==h) for l in range(d-1)] for h in range(d-1)] for i in range(m)]
    h = 2*d*d-2*d+1
    for _ in range(100):
        P = list(zip(*(rng.sample(range(p),m) for _ in range(d-1))))
        V = {}
        for i,j in edges:
            v = [1]+[(b-a)*pow(c-e,-1,p)%p for a,b,c,e in zip(ones[i],ones[j],P[i],P[j])]
            assert all((a-b)%p==0 for a,b in zip(lower(v,i),lower(v,j)))
            V[i,j] = v+[a%p for a in lower(v,i)]
        flows = [flow(e,V[e]) for e in edges]
        if rank(flows,p)==h:break
    else:raise ValueError('No full edge rank')
    normals=null_lines()
    assert all(rank(normals[i]+normals[j],p)==n-1 for i,j in edges)
    assert all(rank(normals[i]+normals[j]+normals[k],p)==n for i,j,k in combinations(range(m),3))
    def local(l):
        return [edges.index(e) for e in combinations([0,1,2*l,2*l+1],2)]
    for l in range(1,d):
        ids=local(l)
        assert rank([flows[e] for e in ids],p)==5
        assert all(rank([flows[e] for e in ids if e!=f],p)==5 for f in ids)
    for _ in range(500):
        a=[rng.randrange(1,p) for e in edges]
        w=[sum(x*y for x,y in zip(a,c))%p for c in zip(*flows)]
        low=[w[k:k+n] for k in range(0,len(w),n)]
        if rank(low,p)!=n:continue
        if not all(v[t] for i,v in enumerate(low) for t in range(1,d) if t!=g(i)): continue
        # At i choose any group different from its own. The two edges to
        # that group form one class, all other incident edges the other.
        ok=True
        for i in range(m):
            for t in range(1,d):
                if t==g(i): continue
                for side in (0,1):
                    lines=[V[tuple(sorted((i,j)))] for j in range(m)
                           if j!=i and (g(j)==t)==side]
                    if rank(lines,p)==rank(lines+[low[i]],p):
                        ok=False
        if d==3:
            for i in range(m):
                lines=[V[tuple(sorted((i,j)))] for j in range(m) if i!=j]
                if any(rank(list(B)+[low[i]],p)<3 for B in combinations(lines,2)):
                    ok=False
        if not ok:continue
        # An edge subset spans the relation iff adjoining it preserves rank.
        # Exclude all supports of size h-1 via dependence elimination.
        # Full brute force for d=3, dependence argument for larger d.
        choices=[]
        for l in range(1,d):
            ids=local(l)
            group=[flows[e] for e in ids]
            # Get kernel by dropping e0=(0,1), normalized coefficient 1 there.
            ker=[1]; residual=group[0]
            for j in range(1,6):
                other=group[j+1:]
                for scalar in range(1,p):
                    new=[(a+scalar*b)%p for a,b in zip(residual,group[j])]
                    if rank(other+[new],p)==len(other):
                        ker.append(scalar); residual=new; break
                else:raise ValueError('No kernel')
            assert not any(residual)
            shifts={(-a[e]*pow(x,-1,p))%p for e,x in zip(ids[1:],ker[1:])}
            if len(shifts)<5:break
            choices.append(shifts)
        if len(choices)==d-1 and all((a[0]+sum(z))%p for z in product(*choices)):break
    else:raise ValueError('No high cost relation')
    if d==3:
        assert all(rank(list(B),p)<rank(list(B)+[w],p)
                   for B in combinations(flows,h-1))
    print(f'F_{p}, m={m}, n={n}, edge rank={h}, c={h}, span={rank(low,p)}, two conditioning sets verified per reader')
    print('P rows:',P)
    print('flow coefficients in lexicographic edge order:',a)
if __name__=='__main__':
    for d in (3,4,5):
        check(d,{3:23,4:53,5:257}[d])
