from itertools import product
from functools import cache
from collections import deque
# Three-cup case. Generate all ranks by taking the free matroid, rank-one
# matroids on eligible nonempty subsets, and all their duals.
S=range(8)
F=[(0,)] + [tuple(i for i in (1,2,4) if i&s) for s in range(1,8)]
F+= [tuple(7^i for i in f) for f in F]
def sums(a): return [sum(x for i,x in enumerate(a) if s>>i&1) for s in S]
days=[]
for f in F:
 r=[4*max((s&b).bit_count() for b in f) for s in S]
 for x in product(range(5),repeat=3):
  if all(a<=b for a,b in zip(sums(x),r)): days.append((f,x))
seen={(0,0,0)}
queue=deque(seen)
count=0
while queue:
 c=queue.popleft()
 for f,x in days:
  a=[y+z for y,z in zip(c,x)]
  w=sums(a)
  top=max(w[b] for b in f)
  for b in f:
   if w[b]!=top:continue
   count+=1
   d=tuple(max(0,v-4*(b>>i&1)) for i,v in enumerate(a))
   assert all(v<=2*s.bit_count()*(5-s.bit_count()) for s,v in enumerate(sums(d)))
   if d not in seen:
    seen.add(d)
    queue.append(d)
print('three-cup quarter-grid D=0 states',len(seen),'transitions',count)
# Three lines in the binary plane, as bitsets of vectors.
def join(A,B): return {x^y for x in A for y in B}
for h in range(1,41):
 M=set(range(4))
 A=[M]
 for line in [1]*h+[2]*h+[3]*(2*h):
  A=[join(a&{0,line},b) for a,b in zip(A,[{0}]+A)]+[M]
 assert min(i for i,s in enumerate(A) if len(s)>1)==h and A.index(M)==3*h
print('three-line examples verified through k=160')
