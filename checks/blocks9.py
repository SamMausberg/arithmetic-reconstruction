from itertools import product
from functools import lru_cache
from collections import Counter

def blocks(p):
 def mv(a,v):
  x,y,z,w=a
  return ((x*v[0]+y*v[1])%p,(z*v[0]+w*v[1])%p)
 def mul(a,b):
  x,z=mv(a,b[::2]); y,w=mv(a,b[1::2])
  return (x,y,z,w)
 def add(a,b):
  return tuple((x+y)%p for x,y in zip(a,b))
 def ax(i): return frozenset((0,)*i + v + (0,)*(4-i) for v in V)
 def point(a,b): return frozenset(mv(a,v)+mv(b,v)+v for v in V)
 @lru_cache(maxsize=65536)
 def join(X,Y):
  assert len(X&Y)==1
  return frozenset(add(x,y) for x in X for y in Y)
 V=list(product(range(p),repeat=2))
 A=list(product(range(p),repeat=4))
 Z=A[0]; E=(1,0,0,1)
 X,Y,O=map(ax,(0,2,4)); D=point(E,E)
 XY,OX,OY=join(X,Y),join(O,X),join(O,Y)
 I=OX&join(Y,D); J=OY&join(X,D); T=XY&join(I,J)
 assert I==point(E,Z) and J==point(Z,E)
 for a,b in product(A,repeat=2):
  P,Pb=point(a,Z),point(b,Z)
  Qb=join(Pb,T)&OY
  assert Qb==point(Z,b)
  ab=join(P,Y)&join(Qb,X)
  assert ab==point(a,b)
  assert join(ab,T)&OX==point(add(a,b),Z)
  g=join(I,Y)&join(Qb,X)
  h=join(O,g)&join(P,Y)
  assert g==point(E,b) and h==point(a,mul(b,a))
  assert join(join(h,X)&OY,T)&OX==point(mul(b,a),Z)
  assert len(P&join(Pb,Y))*len({add(mv(a,v),tuple(-t for t in mv(b,v))) for v in V})==p**2
 print('blocks',p,len(A)**2,'ordered pairs OK')

def observations(p,s,n=3):
 from math import log
 m=p**s
 V=list(product(range(m),repeat=n))
 index=dict(zip(V,range(len(V))))
 def scaled(k,v):
  return tuple((k*x)%m for x in v)
 def image(A,k):
  return frozenset(index[scaled(p**k,V[i])] for i in A)
 def join(A,B):
  return frozenset(index[tuple((x+y)%m for x,y in zip(V[i],V[j]))] for i in A for j in B)
 spans={frozenset(index[scaled(k,v)] for k in range(m)) for v in V}
 Z=frozenset({0})
 spaces={Z}
 for j in range(n):
  if j==0:
   adds=spans
  else:
   adds={join(A,B) for A in new for B in spans if not B<=A}
  new=adds-spaces
  spaces.update(new)
 restr={q: frozenset(i for i,v in enumerate(V) if all(x%(p**a)==0 for x,a in zip(v,q))) for q in product(range(s+1),repeat=n)}
 singles={q for q in restr if sum(t>0 for t in q)==1}
 pairs=0; violations=0; tests=0
 for C in spaces:
  cost={C:0}
  for q,R in restr.items():
   K=C&R
   cost[K]=min(cost.get(K,n+1),sum(t>0 for t in q))
  P=sorted(cost,key=len,reverse=True)
  h={}; step={}
  for Y in P:
   h[Y]=max((h[T]+1 for T in P if T>Y),default=0)
   assert p**h[Y]*len(Y)==len(C)
   step[Y]=[T for T in P if T>Y and h[T]==h[Y]-1]
  for X in P:
   for Y in P:
    if X>=Y:
     pairs+=1; T=Y; U=X
     while T<X:
      covers=[c for c in step[T] if c<=X]
      W=min((a for a in P if all(a>=c for c in covers)),key=len)
      d=min(cost[A] for A in P if A&X==T)
      B=image(U,1)
      assert p**d*len(B)*len(U&Y)==len(U)*len(B&Y)
      assert d==h[T]-h[W]
      U=B;T=W;tests+=1
  bad=0
  for X,Y in product(P,repeat=2):
   if X>=Y or Y>=X:continue
   W=min((a for a in P if a>=X and a>=Y),key=len)
   delta=cost[W]+cost[X&Y]-cost[X]-cost[Y]
   if delta>0:
    if delta==1 and (cost[X]==1 or cost[Y]==1): bad=2; break
    bad=1
  assert bad!=1
  violations+=int(bad==2)
 print('obs',p,s,n,len(spaces),pairs,tests,violations,'OK')
blocks(2)
blocks(3)
observations(3,2)
observations(2,3)
