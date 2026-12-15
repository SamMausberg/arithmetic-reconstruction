"""Nested unit minors in §8. Test all pairs in Bruhat order through n=5."""
from itertools import permutations
from functools import lru_cache
from math import comb


def comparable(u,v):
    return all(sorted(u[:i])>=sorted(v[:i]) and
               all(x>=y for x,y in zip(sorted(u[:i]), sorted(v[:i])))
               for i in range(1,len(u)))


def inv(u): return sum(a>b for i,a in enumerate(u) for b in u[i+1:])


def exchange(u,i): return u[:i]+(u[i+1],u[i])+u[i+2:]


@lru_cache(None)
def triangular(u,v):
    n=len(u)
    if inv(u)==0:
        assert u==v
        return tuple(tuple(int(i==j) for i in range(n)) for j in range(n))
    i=next(i for i in range(n-1) if u[i]>u[i+1])
    down = v[i]>v[i+1]
    z = [list(row) for row in triangular(exchange(u,i),exchange(v,i) if down else v)]
    c=(int(not down)-z[i+1][i])//z[i][i]
    z[i+1]=[x+c*y for x,y in zip(z[i+1],z[i])]
    z[i],z[i+1]=z[i+1],z[i]
    if down:
        for row in z: row[i],row[i+1]=row[i+1],row[i]
    else:
        c=z[i][i+1]
        for row in z: row[i+1]-=c*row[i]
    return tuple(map(tuple,z))


def det(z):
    if len(z)==1: return z[0][0]
    return sum((-1)**i*x*det(tuple(t[:i]+t[i+1:] for t in z[1:]))
               for i,x in enumerate(z[0]) if x)


for n in range(1,6):
    hits=0
    for u in permutations(range(n)):
        for v in permutations(range(n)):
            if not comparable(u,v): continue
            hits+=1
            assert u==v or inv(u)>inv(v)
            z=triangular(u,v)
            assert all(all(not x for x in row[i+1:]) for i,row in enumerate(z))
            for y in range(n):
                cut=tuple(tuple(x for x,b in zip(row,v) if b<=y)
                          for row,a in zip(z,u) if a<=y)
                assert abs(det(cut))==1
    print(f'n={n}: {hits} ordered pairs, break bound {comb(n,2)}')
