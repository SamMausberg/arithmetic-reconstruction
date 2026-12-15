"""Finite cross-checks for the two papers. Python >=3.10, standard library.
Run with asserts enabled. These enumerations supplement proofs.
"""
from collections import Counter
from functools import lru_cache
from itertools import product, combinations, combinations_with_replacement, permutations
from math import comb
import random
assert __debug__

def basis(it):
    piv = {}
    for row in it:
        while row:
            p = row.bit_length()-1
            if p not in piv:
                piv[p]=row
                break
            row ^= piv[p]
    return tuple(piv.values())

def space(it):
    u = {0}
    for r in basis(it): u |= {x^r for x in u}
    return frozenset(u)

def dot(x,y): return (x&y).bit_count() % 2

@lru_cache(None)
def add2(X,Y): return frozenset(x^y for x in X for y in Y)

@lru_cache(None)
def d2(X,Y,Z):
    return (len(X&add2(Y,Z))//len(add2(X&Y,X&Z))).bit_length()-1

def gf16(x,y):
    z=0
    for _ in range(4):
        if y&1: z ^= x
        x <<= 1
        if x&16: x ^= 19
        y >>= 1
    return z
mul = [[gf16(i,j) for j in range(16)] for i in range(16)]
inv = [0]+[mul[x].index(1) for x in range(1,16)]

def rank16(A):
    piv={}
    for row in A:
        for i,x in enumerate(row):
            if not x: continue
            if i not in piv:
                piv[i]=[mul[t][inv[x]] for t in row]
                break
            for j,t in enumerate(piv[i]): row[j] ^= mul[x][t]
    return len(piv)

def triples_and_four():
    V=frozenset(range(8))
    spaces=sorted({space(t) for t in product(range(8),repeat=3)},key=lambda x:(len(x),sorted(x)))
    pairs=[(l,u) for l in spaces for u in spaces if l<=u]
    assert len(spaces)==16 and len(pairs)==66
    middle={p:[s for s in spaces if p[0]<=s<=p[1]] for p in pairs}
    left={s:basis(s) for s in spaces}
    right={s:basis(a for a in V if not any(dot(a,b) for b in s)) for s in spaces}
    atoms = [(a,b,sum(b<<(3*i) for i in range(3) if (a>>i)&1)) for a in range(1,8) for b in range(1,8)]
    masks=[sum((1<<i) for i,(a,b,_) in enumerate(atoms) if b in u or not any(dot(a,x) for x in l)) for l,u in pairs]
    I=1+16+256
    @lru_cache(None)
    def shortest(m):
        allowed=[t for i,(_,_,t) in enumerate(atoms) if m>>i&1]
        seen={0}
        for d in range(1,10):
            new=seen|{a^b for a in seen for b in allowed}
            if I in new: return d
            if new==seen: return 'infinite'
            seen=new
        raise AssertionError
    stats=Counter()
    for i,j,k in combinations_with_replacement(range(66),3):
        B=[pairs[i],pairs[j],pairs[k]]
        L,U=zip(*B)
        zero=L[0]&add2(L[1],L[2])<=add2(U[0]&U[1],U[0]&U[2])
        c=shortest(masks[i]&masks[j]&masks[k])
        assert c==(3 if zero else 'infinite')
        stats['finite' if zero else 'infinite']+=1
        if add2(L[0],add2(*L[1:]))!=V or len(U[0]&U[1]&U[2])>1: continue
        # The twisted block has at most three rows, so a minor has degree
        # at most 3. Substitution of a degree-four element preserves rank.
        M=[[(2 if (s,t)==(1,0) else 1)*dot(u,l) for t,v in enumerate(L) for l in left[v]]
                 for s,w in enumerate(U) for u in right[w]]
        r=rank16(M)
        mind=min(d2(*Y) for Y in product(*(middle[p] for p in B)))
        assert mind==r-3
        if zero: assert c==r
        stats['pencil']+=1
    print("F2^3 triples up to permutation:",dict(stats))
    first=set(masks)
    for _ in range(3): first={m&z for m in first for z in masks}
    hist=Counter(shortest(m) for m in sorted(first))
    print("F2^3 distinct allowed sets at four labels:",len(first),dict(hist))
    while True:
        new={m&z for m in first for z in masks}
        if new==first:break
        first=new
    hist=Counter(shortest(m) for m in sorted(first))
    print("F2^3 closed under all additional labels:",len(first),dict(hist))

def triple5():
    a,b,c,h,g=[1<<i for i in range(5)]
    L=[space(z) for z in [(a^c,a^h),(b^a,g),(c^b,h^g)]]
    U=[space(z) for z in [(a,c,h),(a,b,g),(b,c,h^g)]]
    assert L[0]&add2(*L[1:])<=add2(U[0]&U[1],U[0]&U[2])
    changes=Counter(d2(*Y) for Y in product(*zip(L,U)))
    assert min(changes)==1
    print("Five-dimensional counterexample, all eight intermediate defects over F2:",dict(changes))
    # Rows (quotients) and columns (generators) over the integers.
    C=[[1,0,-1,0,0],[1,0,0,1,0],[-1,1,0,0,0],[0,0,0,0,1],[0,-1,1,0,0],[0,0,0,-1,-1]]
    H=[[0,1,0,0,0],[0,0,0,0,1],[0,0,1,0,0],[0,0,0,1,0],[1,0,0,0,0],[0,0,0,1,-1]]
    for row,col in permutations(range(3),2):
        coeff=[0]*3
        for s in permutations(range(6)):
            sign=(-1)**sum(s[i]>s[j] for i,j in combinations(range(6),2))
            for i,j in enumerate(s):
                sign*=sum(u*v for u,v in zip(H[i],C[j]))
            coeff[sum((i//2,j//2)==(row,col) for i,j in enumerate(s))]+=sign
        assert coeff==[-1,2,-1]
    print("All six integral twists have determinant -(t-1)^2.")

def budget():
    # Identify (Z/4)^5 with two five-bit words (low and high).
    def add(a,b):return a^b^((a&b&31)<<5)
    def neg(a):return a^((a&31)<<5)
    def ext(S,x):return frozenset(add(y,t) for y in S for t in (0,x,neg(x),add(x,x)))
    def gen(*v):
        S={0}
        for x in v:S=ext(S,x)
        return S
    a,b,c,h,g=[1<<i for i in range(5)]
    X=[gen(add(a,neg(c)),a+h,a*32,c*32),gen(add(b,neg(a)),g,a*32,b*32,h*32),
       gen(add(c,neg(b)),neg(h+g),b*32,c*32)]
    U=[ext(l,x) for l,x in zip(X,(a,b,c))]
    Y=[{ext(l,x) for x in range(1024) if add(x,x) in l} for l in X]
    assert [len(y) for y in Y]==[8,8,8] and all(z in y for z,y in zip(U,Y))
    def sum4(S,T):return {add(s,t) for s in S for t in T}
    assert X[0]&sum4(X[1],X[2])<=sum4(U[0]&U[1],U[0]&U[2])
    hist=Counter()
    for A,B,C in product(*Y):
        # length of the sum by two applications of |D+E|=|D||E|/|D intersect E|
        d=len(A&sum4(B,C))//len(sum4(A&B,A&C))
        hist[d.bit_length()-1]+=1
    print("All unit enlargements over Z/4, defect length counts:",dict(hist))
    assert hist=={1:256,2:256}

def rank(A,p):
    B=[list(map(lambda a:a%p,r)) for r in A]
    i=0
    for j in range(len(B[0])):
        z=next((u for u in range(i,len(B)) if B[u][j]),None)
        if z is None: continue
        B[i],B[z]=B[z],B[i]
        for r in range(i+1,len(B)):
            t=(B[r][j]*pow(B[i][j],-1,p))%p
            if t: B[r]=[(a-t*b)%p for a,b in zip(B[r],B[i])]
        i+=1
        if i==len(B): break
    return i

def edges_and_interpolation():
    def mat(weights):
        M=[[0]*4 for _ in range(4)]
        for (i,j),w in zip(combinations(range(4),2),weights):
            k,l=sorted(set(range(4))-{i,j})
            a=w*(-1)**(i+j-1)
            M[k][i]+=a; M[l][i]-=a; M[k][j]-=a; M[l][j]+=a
        return M
    assert mat((0,1,2,3,5,4))==[[0,-2,1,1],[1,0,-3,2],[-2,5,0,-3],[1,-3,2,0]]
    assert mat((0,1,-1,-1,1,0))==[[0,-2,1,1],[-2,0,1,1],[1,1,0,-2],[1,1,-2,0]]
    for p in (2,3,5,7,11):
        assert rank([sum(mat([int(i==j) for i in range(6)]),[]) for j in range(6)],p)==5
    def poly(roots):
        v=[1]
        for a in roots:v=[s-a*t for s,t in zip([0]+v,v+[0])]
        return v
    dims=[]
    for n in range(2,9):
        inds=set(range(2*n-2))
        A=[[x*y for x in poly(J) for y in poly(inds-set(J))] for J in combinations(inds,n-1)]
        dims.append(rank(A,101))
        assert dims[-1]==(n-1)**2+1
        M=[[0]*n for _ in range(n)]
        for j in range(n):
            S={(j+i)%(2*n-2) for i in range(n-1)}
            for i,x in enumerate(poly(S)):
                for l,y in enumerate(poly(inds-S)): M[i][l]+=x*y
        assert rank(M,101)==n
    print("Six edge tensors have rank 5 over F2,F3,F5,F7,F11. Interpolation spans over F101, n=2,...,8:",dims)

def colouring():
    # Test every graph through five vertices against the one-product condition.
    counts=Counter()
    for n in range(1,6):
        edges=list(combinations(range(n),2))
        proper={sum((1<<i) for i,(s,t) in enumerate(edges) if x[s]!=x[t]) for x in product(range(3),repeat=n)}
        wedge={sum((1<<i) for i,(s,t) in enumerate(edges) if ((x[s]&1)*(x[t]>>1))^((x[t]&1)*(x[s]>>1))) for x in product(range(4),repeat=n)}
        for graph in range(1<<len(edges)):
            yes=any(graph&z==graph for z in proper)
            assert yes==any(graph&z==graph for z in wedge)
            counts[yes]+=1
    print("Labeled graphs on 1 to 5 vertices, colourable or not:",dict(counts))
    # Average in the F5 reduction, including all zero-sum correction blocks.
    for i,j in product(range(3),repeat=2):
        J=[[sum((p[i]==u and p[j]==v) for p in permutations(range(3)))%5 for v in range(3)] for u in range(3)]
        D=[[(int(u==v)*2 if i==j else int(u!=v))%5 for v in range(3)] for u in range(3)]
        assert J==D
        C=[[(4-x)%5 for x in row] for row in J]
        assert not any(sum(r)%5 for r in C+list(zip(*C)))
    print("All 9 colour-pair averages and nonedge corrections checked over F5.")

def progress():
    # Compute exact one-step distributions for all three-variable spaces
    # containing the affine forms and all surviving nonzero tests.
    V=range(256)
    L=space([255,170,204,240])
    spaces={L}
    for _ in range(4):
        spaces|={space(basis(w)+(v,)) for w in spaces for v in V}
    def deg(w,l):
        b=basis(w)
        for d in (1,2,3):
            for c in combinations(b,d):
                p=255
                for x in c:p&=x
                if dot(p,l):return d
        raise AssertionError
    n=0
    for W in spaces:
        for y in V[1:]:
            if any(dot(y,v) for v in basis(W)):continue
            d=deg(W,y)
            possible={a&b for a in W for b in W}
            wins={x for x in possible if deg(space(basis(W)+(x,)),y)<d}
            hit=sum((a&b) in wins for a in W for b in W)
            assert hit*(1<<(2*d-1))>=((1<<d)-1)*((1<<(d-1))-1)*len(W)**2
            n+=1
    print("Progress probability at least p_d for all",n,"surviving (span,test) pairs on three bits.")

if __name__=='__main__':
    triple5()
    budget()
    triples_and_four()
    edges_and_interpolation()
    colouring()
    progress()
