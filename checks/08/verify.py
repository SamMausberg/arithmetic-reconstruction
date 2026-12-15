"""Independent verifier. Use literal permutations of the 16 signed basis vectors.
Run with assertions enabled. No imports from the search program."""
from itertools import product
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Assertions are required")

one=tuple(range(16))
def times(x,y):
    return tuple(x[i] for i in y)

def power(x,n):
    out=one
    for _ in range(n):out=times(out,x)
    return out

def inverse(x):
    return tuple(x.index(i) for i in one)

def affine(u,b,v=0):
    return signed(tuple((u*i+b)%8 for i in range(8)),v)

def signed(p,v):
    return tuple(p[i%8]+8*((i//8)^((v>>p[i%8])&1)) for i in one)

def bits(x):
    return sum(1<<(j%8) for j in x[:8] if j>=8)

def tr(x):
    return sum((x[i]==i)-(x[i]==i+8) for i in range(8))

def closure(xs):
    seen={one}
    queue=[one]
    for x in queue:
        for s in xs:
            y=times(x,s)
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return seen

def kernel(d):
    return [v for v in range(256) if all(
        sum((v>>((j+k)%8))&1 for k in range(d+1) if (k&d)==k)%2==0 for j in range(8))]

def triples(d):
    A=kernel(d)
    assert len(A)==2**d
    norm=[min(x^a for a in A) for x in range(256)]
    reps=sorted(set(norm))
    for i in (0,1):
        T=affine(1,1,i)
        if bits(power(T,8)) not in A:continue
        # Restrict first by the two conjugation relations.
        def choices(u):
            for j in reps:
                X=affine(u,0,j)
                if bits(times(X,X)) not in A:continue
                if norm[bits(times(X,T))]==norm[bits(times(power(T,u),X))]:yield j
        moves=[]
        for v in range(256):
            X=affine(1,0,v)
            def change(Y):return norm[bits(times(X,times(Y,X)))]
            if change(T)==i:moves.append((change(affine(7,0)),change(affine(5,0))))
        for j,k in product(choices(7),choices(5)):
            R,S=affine(7,0,j),affine(5,0,k)
            if norm[bits(times(R,S))]!=norm[bits(times(S,R))]:continue
            if min((norm[j^a],norm[k^b]) for a,b in moves)==(j,k):
                yield (d,i,j,k)

def group(key):
    d,i,j,k=key
    A=kernel(d)
    E=closure([affine(1,1,i),affine(7,0,j),affine(5,0,k)]+[affine(1,0,a) for a in A])
    assert len(E)==32*2**d
    return E

def check_collision(E,n,rows):
    lookup={0:(1,0),1:(1,1),2:(7,0),3:(5,0),4:(1,2),12:(5,2),21:(1,4),26:(3,4)}
    gs=[(affine(*lookup[g],v),e) for g,v,e in rows]
    chi={one:0}
    todo=[one]
    for x in todo:
        for s,k in gs:
            z=times(x,s)
            val=(chi[x]+k)%n
            if z in chi:assert chi[z]==val
            else:
                chi[z]=val
                todo.append(z)
    assert chi.keys()<=E and len(chi)*8==len(E)
    assert all(any(x[i]%8!=i for x in chi) for i in range(8))
    # Left cosets, then traces of the corresponding monomial matrices.
    pool=set(E)
    cosets=[]
    while pool:
        x=min(pool)
        cosets.append((x,inverse(x)))
        pool.difference_update(times(x,j) for j in chi)
    assert len(cosets)==8 and n in (2,4,8,16)
    for x in E:
        a=[0]*n
        for y,yinv in cosets:
            h=times(yinv,times(x,y))
            if h in chi:a[chi[h]]+=1
        a[0]-=tr(x)
        assert a[:n//2]==a[n//2:]

def positive(E):
    # All subgroup candidates must meet the class lower bounds.
    el=[one]+sorted(E-{one})
    loc={x:i for i,x in enumerate(el)}
    size=len(el)//8
    mult=[[loc[times(x,y)] for y in el] for x in el]
    inv=[loc[inverse(x)] for x in el]
    conj=[[mult[mult[x][y]][inv[x]] for y in range(len(el))] for x in range(len(el))]
    classes=[]
    unseen=set(range(len(el)))
    while unseen:
        x=min(unseen)
        C={row[x] for row in conj}
        unseen-=C
        k=len(C)*tr(el[x])
        assert k%8==0
        if k:classes.append((C,k//8))
    assert sum(abs(k) for C,k in classes)>size//2
    classes.sort(key=lambda u:len(u[0]))
    def extend(S,a):
        Y=list(S)
        found=set(S)
        for u in Y:
            x=mult[u][a]
            if x in found:continue
            for y in S:
                v=mult[x][y]
                if v not in found:
                    found.add(v)
                    Y.append(v)
            if len(Y)>size:return None
        if size%len(Y):return None
        return frozenset(found)
    seen=set()
    final=[]
    def search(S):
        if S is None or S in seen:return
        seen.update(frozenset(row[x] for x in S) for row in conj)
        missing=[(C-S,abs(k)-len(C&S)) for C,k in classes if len(C&S)<abs(k)]
        if len(S)+sum(t for _,t in missing)>size:return
        if missing:
            for x in sorted(missing[0][0]):search(extend(S,x))
        else:
            assert len(S)==size
            final.append(S)
    search(frozenset([0]))
    congruent=0
    for S in final:
        if any(all(el[x][i]%8==i for x in S) for i in range(8)):
            congruent+=1
            continue
        sign={x:int(k<0) for C,k in classes if len(C&S)==abs(k) for x in C&S}
        assert any(mult[x][y] in sign and sign[mult[x][y]]!=sign[x]^sign[y] for x in sign for y in sign)
    assert congruent==1
    return len(final),len(final)-1

def obstruction(key,E):
    d,i,j,k=key
    block=[(b,u) for b in range(0,8,d) for u in (1,3,5,7)]
    section={}
    for b,u in block:
        p=affine(u,b)
        section[b,u]=min((x for x in E if x[0]%8==b and x[1]%8==p[1]),key=bits)
    for (b,u),(a,v) in product(block,repeat=2):
        f=times(section[b,u],section[a,v])
        z=times(f,inverse(section[(b+u*a)%8,(u*v)%8]))
        right={1:(v in (3,5))^bool(j and (v in (3,7))),2:v in (3,7),4:a//4}[d]
        assert (bits(z)&1)==((b//d)%2)*right
    if d==1:
        # Inertia and Frobenius in the splitting field of X^8-5
        Is=[x for x in E if x[0]%2 and (x[1]-x[0])%8==1]
        Fs=[x for x in E if (x[1]-x[0])%8==5]
        assert len(Is)==8 and len(Fs)==16
        assert all(times(y,x)!=times(power(x,5),y) for x,y in product(Is,Fs))
    else:
        cs=[x for x in E if x[0]%2==0 and (x[1]-x[0])%8==7]
        assert len(cs)==4*2**d and all(times(x,x)!=one for x in cs)
    return len(section)**2

def split23():
    points=[(1,0),(0,1),(1,1),(1,2),(2,0),(0,2),(2,2),(2,1)]
    M=set()
    for a,b,c,d in product(range(3),repeat=4):
        if (a*d-b*c)%3:
            p=tuple(points.index(((a*x+b*y)%3,(c*x+d*y)%3)) for x,y in points)
            M.update(signed(p,17*v) for v in range(16))
    assert len(M)==768
    return M

if __name__=='__main__':
    samples=json.loads(Path(__file__).with_name('witnesses.json').read_text())
    W={(d,*v):(n,rows) for d,v,n,rows in samples}
    keep={(1,0,0,85),(1,0,85,85),(2,0,51,0),(4,1,14,10)}
    assert set(W).isdisjoint(keep) and len(W)==len(samples)==27
    for d in range(5):
        keys=set(triples(d))
        assert keys=={x for x in set(W)|keep|{(0,0,0,0)} if x[0]==d}
        print('dimension',d, 'normalized triples',len(keys))
        for key in sorted(keys):
            E=group(key)
            if key in W:check_collision(E,*W[key])
            elif key in keep:
                print(' ',key,'subgroups, rejected',positive(E),'factor pairs',obstruction(key,E))
    print('8T23 split case, subgroups, rejected',positive(split23()))
    print('All 27 collisions, five positive cases, four cocycles and the example at 5 verified.')
