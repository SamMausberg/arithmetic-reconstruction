"""Exhaust all subspaces of F_3^3 and the restricted identities of Paper 5."""
from itertools import product

V = frozenset(product(range(3), repeat=3))
zero = frozenset({(0, 0, 0)})
def add(A,B):
    return frozenset(tuple((x+y)%3 for x,y in zip(a,b)) for a in A for b in B)
def join(terms):
    s=zero
    for X in terms:
        s=add(s,X)
    return s
def meet(terms):
    r=V
    for X in terms:
        r=r & X
    return r
def line(a):
    return frozenset(tuple((t*x)%3 for x in a) for t in range(3))
def ker(a):
    return frozenset(v for v in V if sum(x*y for x,y in zip(a,v))%3==0)

planes=tuple(frozenset(v for v in V if v[i]==0) for i in range(3))
one=(1,1,1)
L=(line(one),)+planes
U=(ker(one),)+planes
spaces={zero,V}|{line(v) for v in V-zero}|{ker(v) for v in V-zero}
assert len(spaces)==28
poss=[(W,)+planes for W in spaces if L[0]<=W<=U[0]]
assert len(poss)==2 and L in poss and U in poss

def tests():
    for i in range(4):
        rest=[j for j in range(4) if i!=j]
        for choices in product(range(3),repeat=3):
            T=[j for j,c in zip(rest,choices) if c==1]
            J=[j for j,c in zip(rest,choices) if c==2]
            yield i,T,J
def defect(X,i,T,J):
    W=meet(X[t] for t in T)
    Z=W & X[i]
    return Z & join(W & X[j] for j in J),join(Z & X[j] for j in J)
for t in tests():
    assert defect(L,*t)[0] <= defect(U,*t)[1],t
print(len(list(tests())),'induced maps vanish.')
for X in poss:
    count=sum(a!=b for a,b in (defect(X,*t) for t in tests()))
    assert count>0
    print('First member size',len(X[0]),'has',count,'failed identities.')
rankone={(v,w) for v in V-zero for w in V-zero if all(v in b or a<=ker(w) for a,b in zip(L,U))}
assert not rankone
print('No admissible rank-one map.')

# The second configuration, for a single copy over F_3.
from itertools import combinations_with_replacement
labels=list(product([0,1],[1,2]))
L2=tuple(line((s,0,1) if i==0 else (0,s,1)) for i,s in labels)
U2=tuple(frozenset(x for x in V if x[i]==(s*x[2])%3) for i,s in labels)
assert all(X<=Y for X,Y in zip(L2,U2))
assert all(defect(L2,*t)[0] <= defect(U2,*t)[1] for t in tests())
maps={tuple((x*y)%3 for x in v for y in w)
      for v in V-zero for w in V-zero if all(v in b or a<=ker(w) for a,b in zip(L2,U2))}
unit=(1,0,0,0,1,0,0,0,1)
def is_unit(terms):
    return tuple(sum(entries)%3 for entries in zip(*terms))==unit
length=next(k for k in range(1,5) if any(is_unit(ts) for ts in combinations_with_replacement(maps,k)))
assert length==4
print('Second example, one copy over F_3:',len(maps),'different admissible rank-one maps, minimum length',length)
