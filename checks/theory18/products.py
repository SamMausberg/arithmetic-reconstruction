"""Exhaust all three-term complexes of cyclic Z/4-modules, including zero terms."""
from itertools import product
from math import gcd, prod
from collections import defaultdict,Counter
def arrow(a,b):
    return [x for x in range(b) if a*x%b==0]
complexes=[((a,b,c),(x,y)) for a,b,c in product((1,2,4),repeat=3)
           for x,y in product(arrow(a,b),arrow(b,c)) if x*y%c==0]
def reduce_candidate(A,discard):
    (a,b,c),(x,y)=A
    if a==b and gcd(x,b)==1:
        a,b,x=1,1,0
    if b==c and gcd(y,c)==1:
        b,c,y=1,1,0
    if discard and y==0:
        c=1
    return a,b,c,gcd(b,x),gcd(c,y)
def penultimate(A,B):
    (a,b,c),(x,y)=A
    (e,f,g),(u,v)=B
    c0=gcd(a,e)
    c1=(gcd(b,e),gcd(a,f))
    c2=(gcd(c,e),gcd(b,f),gcd(a,g))
    im0={(x*j%c1[0], u*j%c1[1]) for j in range(c0)}
    im1={(y*i%c2[0], (x*j-u*i)%c2[1], v*j%c2[2]) for i,j in product(range(c1[0]),range(c1[1]))}
    return prod(c1)//(len(im0)*len(im1))
def top(A):
    (_,_,c),(_,y)=A
    return tuple(gcd(c,y,e) for e in (2,4))
def check(d):
    F=defaultdict(set)
    G=defaultdict(set)
    for A in complexes:
        signature=tuple(penultimate(A,B) for B in complexes)
        if not d: signature+=top(A)
        key=reduce_candidate(A,d)
        F[key].add(signature)
        G[signature].add(key)
    assert all(len(s)==1 for s in F.values()) and all(len(s)==1 for s in G.values())
    print('discard top stalk' if d else 'retain top stalk',len(F),'classes')
    return F
print(len(complexes),'cyclic complexes,',len(complexes)**2,'ordered tensor pairs')
for d in (True,False): check(d)
A=((2,4,2),(2,1))
Z=((1,1,1),(0,0))
D=((1,2,1),(0,0))
print('nonsplit exact complex tensor degree-1 Z/2 stalk H^1 order',penultimate(A,D))
assert penultimate(A,D)==2 and penultimate(Z,D)==1

# Construct E(A) at the three labels 0,1,2, using basis slices 0,01,02,012.
def vertices(X):
    (a,b,c),(x,y)=X
    return [(1,0,0,0),(1,x,0,0),(1,0,x,0)]
def edges(X):
    (a,b,c),(x,y)=X
    return [((1,x,0,0),(0,-1,1,y)),((1,0,0,0),(0,0,1,0)),((1,0,0,0),(0,1,0,0))]
def amb(X):
    (a,b,c),_=X
    return (a,b,b,c)
def group_order(rows,mods):
    # Embed the ambient finite module into a free module over Z/4.
    rows=[[x*(4//n)%4 for x,n in zip(row,mods)] for row in rows]
    size=1
    for p in (1,2):
        for i in range(len(mods)):
            j=next((j for j,r in enumerate(rows) if r[i]% (2*p)==p),None)
            if j is None: continue
            r=rows.pop(j)
            size*=4//p
            for k,s in enumerate(rows):
                a=(s[i]//p)*(r[i]//p)
                if a: rows[k]=[(v-a*u)%4 for u,v in zip(r,s)]
    assert all(not any(r) for r in rows)
    return size
def outer(u,v): return [a*b for a in u for b in v]
def verify_tuple_pair(A,B):
    mods=[gcd(a,b) for a in amb(A) for b in amb(B)]
    verts=[outer(u,v) for u,v in zip(vertices(A),vertices(B))]
    images=[{tuple(t*x%n for x,n in zip(row,mods)) for t in range(mods[0])} for row in verts]
    h0=len(set.intersection(*images))
    im0=mods[0]**3//h0
    im1=group_order([outer(u,v) for U,V in zip(edges(A),edges(B)) for u,v in product(U,V)],mods)
    c1=prod(mods[i] for i in (0,1,4,5))**3
    h1=c1//(im0*im1)
    h2=prod(mods)//im1
    (a,b,c),(x,y)=A
    (e,f,g),(u,v)=B
    ker0=sum(1 for i in range(gcd(a,e)) if (x*i)%gcd(b,e)==(u*i)%gcd(a,f)==0)
    assert h0==ker0 and h1==penultimate(A,B), (A,B,h1,penultimate(A,B))
    m2=[gcd(c,e),gcd(b,f),gcd(a,g)]
    m3=[gcd(c,f),gcd(b,g)]
    i1=group_order([(y,-u,0),(0,x,v)],m2)
    i2=group_order([(u,0),(y,-v),(0,x)],m3)
    h2s=prod(m2)//(i1*i2)
    assert h2%h2s==0
    return h2//h2s
print('product top/source top histogram',sorted(Counter(verify_tuple_pair(A,B) for A,B in product(complexes,repeat=2)).items()))
def adjunction(A,B):
    # Count chain maps B --> C(E(A)^perp) using character orthogonality.
    # The seven slots are 0,1,2,01,02,12,012, each paired with the four
    # summands of E(A). Constraints require each dual coefficient to vanish
    # on the members at missing indices, then impose the chain condition.
    faces=[(0,),(1,),(2,),(0,1),(0,2),(1,2),(0,1,2)]
    mods=[gcd(B[0][len(S)-1],a) for S in faces for a in amb(A)]
    rows=[]
    for j,S in enumerate(faces):
        for i,ks in enumerate(edges(A)):
            if i in S: continue
            for k in ks:
                row=[0]*len(mods)
                row[4*j:4*j+4]=k
                rows.append(row)
        if len(S)>=2:
            for t in range(4):
                row=[0]*len(mods)
                row[4*j+t]=B[1][len(S)-2]
                for i in range(len(S)):
                    q=faces.index(S[:i]+S[i+1:])
                    row[4*q+t]=(-1)**(i+1)
                rows.append(row)
    return prod(mods)//group_order(rows,mods)
def check_top():
    F=defaultdict(set)
    G=defaultdict(set)
    for A in complexes:
        sig=[]
        for B in complexes:
            mods=[gcd(a,b) for a in amb(A) for b in amb(B)]
            im1=group_order([outer(u,v) for U,V in zip(edges(A),edges(B)) for u,v in product(U,V)],mods)
            h2=prod(mods)//im1
            assert h2==adjunction(A,B),(A,B,h2,adjunction(A,B))
            sig.append(h2)
        signature=tuple(sig)
        key=(A[0],reduce_candidate(A,False))
        F[key].add(signature)
        G[signature].add(key)
    print('top signatures',len(G),'strict types',len(F))
    assert all(len(s)==1 for s in F.values()) and all(len(s)==1 for s in G.values())
check_top()
def combine(rows,vals):
    return [sum(a*b for a,b in zip(vals,entries)) for entries in zip(*rows)]
def verify_cup(A,B):
    # Compose eta(A) tensor eta(B) with the ordered cup formula and verify
    # that the induced maps have zero kernel in degrees 0,1,2.
    (a,b,c),(x,y)=A
    (e,f,g),(u,v)=B
    mods=[gcd(a,b) for a in amb(A) for b in amb(B)]
    m1=[gcd(b,e),gcd(a,f)]
    m2=[gcd(c,e),gcd(b,f),gcd(a,g)]
    m3=[gcd(c,f),gcd(b,g)]
    i0=group_order([(x,u)],m1)
    i1=group_order([(y,-u,0),(0,x,v)],m2)
    i2=group_order([(u,0),(y,-v),(0,x)],m3)
    h1=prod(m1)//(i0*i1)
    h2=prod(m2)//(i1*i2)
    VA,VB=vertices(A),vertices(B)
    EA,EB=edges(A),edges(B)
    VA2=(0,0,0,1)
    V=[outer(VA[t],VB[t]) for t in range(3)]
    pair=[(0,1),(0,2),(1,2)]
    Z0=range(gcd(a,e))
    for q in Z0:
        if (q*x)%m1[0]==(q*u)%m1[1]==0:
            assert all(all((v-w)*q%n==0 for v,w,n in zip(V[0],W,mods)) for W in V)
    image0=[[x*((t==s)-(t==r)) for r,s in pair for x in V[t]] for t in range(3)]
    cup1=[[z for j,(r,s) in enumerate(pair) for z in outer(EA[2-j][1],VB[s])],
          [z for j,(r,s) in enumerate(pair) for z in outer(VA[r],EB[2-j][1])]]
    def iszero(vec,m): return all(not (x%y) for x,y in zip(vec,m))
    z1=[combine(cup1,(i,j)) for i,j in product(*map(range,m1)) if iszero((y*i,x*j-u*i,v*j),m2)]
    for r in z1:
        assert iszero([i-j+k for i,j,k in zip(r[:16],r[16:32],r[32:])],mods)
    assert group_order(image0+z1,mods*3)==h1*group_order(image0,mods*3)
    image1=[outer(p,q) for U,V in zip(EA,EB) for p,q in product(U,V)]
    cup2=[outer(VA2,VB[2]),outer(EA[2][1],EB[0][1]),outer(VA[0],VA2)]
    assert iszero(combine(image0+cup1,[1,1,1,-x,-u]),mods*3)
    for w,coeff in zip(cup1,((y,-u,0),(0,x,v))):
        assert iszero([p-q+r-s for p,q,r,s in zip(w[:16],w[16:32],w[32:],combine(cup2,coeff))],mods)
    z2=[combine(cup2,(i,j,k)) for i,j,k in product(*map(range,m2)) if iszero((i*u+y*j,x*k-v*j),m3)]
    assert group_order(image1+z2,mods)==h2*group_order(image1,mods)
for A,B in product(complexes,repeat=2):
    verify_cup(A,B)
print('Explicit cup checks passed in degrees 0, 1 and 2 for all pairs.')
