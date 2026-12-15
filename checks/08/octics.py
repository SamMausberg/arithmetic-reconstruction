"""Exact enumeration for degree eight. Python 3.10+, standard library only."""
from itertools import product
import json

def affine(a,b):
    return tuple((a*i+b)%8 for i in range(8))

def matrices():
    pts=[(1,0)]
    for _ in range(7):
        x,y=pts[-1]
        pts.append(((x-y)%3,(x+y)%3))
    def mat(a,b,c,d):
        return tuple(pts.index(((a*x+b*y)%3,(c*x+d*y)%3)) for x,y in pts)
    return [mat(1,2,1,1),mat(1,1,0,1)]

def orbit(gens,op,one=0):
    ls=[one]
    seen={one}
    for x in ls:
        for y in gens:
            z=op(x,y)
            if z not in seen:
                seen.add(z)
                ls.append(z)
    return ls

def span(basis):
    s=[0]
    for b in basis:
        s.extend([b^x for x in s])
    return s

def permutation(p,v):
    return sum(1<<p[i] for i in range(8) if (v>>i)&1)

def init(label):
    global G,act,mul,inv,gens,blocks,red,stab,op
    gs=[affine(1,1),affine(7,0),affine(5,0)] if label==15 else matrices()
    compose=lambda p,q: tuple(p[i] for i in q)
    G=orbit(gs,compose,tuple(range(8)))
    assert len(G)=={15:32,23:48}[label]
    assert G[1]==affine(1,1)
    gens=[G.index(g) for g in gs]
    mul=[[G.index(compose(p,q)) for q in G] for p in G]
    inv=[r.index(0) for r in mul]
    act=[[permutation(p,v) for v in range(256)] for p in G]
    blocks=[]
    w=1
    chain=[]
    for _ in range(8):
        chain.insert(0,w)
        w^=act[1][w]
    red=[]
    for d in range(9):
        A=sorted(span(chain[:d]))
        blocks.append(A)
        red.append([min(v^x for x in A) for v in range(256)])
    stab=frozenset(i for i,p in enumerate(G) if p[0]==0)
    op=product_at(0)

def invariant(d):
    return all(act[g][v] in blocks[d] for g in gens for v in blocks[d])

def subgroups():
    # subgroup conjugacy representatives of the unsigned group
    found={frozenset([0]):[]}
    todo=list(found)
    for H in todo:
        for i in range(1,len(G)):
            if i in H: continue
            X=found[H]+[i]
            J=frozenset(orbit(X,lambda x,y:mul[x][y]))
            if J not in found:
                found[J]=X
                todo.append(J)
    taken=set()
    for H in todo:
        if H in taken: continue
        taken.update(frozenset(mul[mul[g][h]][inv[g]] for h in H) for g in range(len(G)))
        if 8*len(H)%len(G)==0 and 8*len(H)//len(G) in [1,2,4,8]:
            yield H

def cocycles(d):
    # Reduce the translation lift modulo changes of signs of the eight axes.
    R=red[d]
    vals=sorted(set(R))
    tx=[R[x^act[1][x]] for x in range(256)]
    tv=[x for x in vals if min(R[x^a] for a in tx)==x]
    changes={tuple(R[x^act[g][x]] for g in gens[1:]) for x in range(256) if tx[x]==0}
    # word tree with the base relations checked during the traversal
    for t in tv:
        for rem in product(vals,repeat=len(gens)-1):
            if any(tuple(R[x^a] for x,a in zip(rem,h))<rem for h in changes):continue
            cc=(t,)+rem
            c=[-1]*len(G)
            c[0]=0
            good=True
            for x in range(len(G)):
                assert c[x]>=0
                for j,g in enumerate(gens):
                    y=mul[x][g]
                    z=R[c[x]^act[x][cc[j]]]
                    if c[y]==-1:c[y]=z
                    elif c[y]!=z:
                        good=False
                        break
                if not good:break
            if good:yield tuple(c)

def product_at(d):
    R=red[d]
    def op(x,y):
        g,h=x>>8,y>>8
        return (mul[g][h]<<8)|R[(x&255)^act[g][y&255]]
    return op

def generators(H,op):
    gs=[]
    T={0}
    for h in sorted(H):
        if h not in T:
            gs.append(h)
            T=set(orbit(gs,op))
    assert H==T
    return gs

def relations(H,op):
    gs=generators(H,op)
    words={0:(0,)*len(gs)}
    ls=[0]
    rows=set()
    for x in ls:
        for j,g in enumerate(gs):
            z=op(x,g)
            w=list(words[x])
            w[j]+=1
            if z in words: rows.add(tuple(a-b for a,b in zip(w,words[z])))
            else:
                words[z]=tuple(w)
                ls.append(z)
    assert set(ls)==H
    return words,rows

def inv_at(d,x):
    g=inv[x>>8]
    return (g<<8)|red[d][act[g][x&255]]

def conjugate(op,T,x,y):
    return frozenset(op(op(x,h),y) for h in T)

def spaces(A):
    ls=[frozenset([0])]
    seen=set(ls)
    for S in ls:
        for a in A:
            if a in S:continue
            T=S.union(a^x for x in S)
            if T not in seen:
                ls.append(T)
                seen.add(T)
    return ls


def lifts(d,c,subs,E):
    # H' has image J, kernel B. Enumerate sections of the preimage of J modulo B.
    mult=lambda x,y:mul[x][y]
    A=blocks[d]
    ss=spaces(A)
    pairs=[(x,inv_at(0,x)) for x in E]
    for J in subs:
        if len(J)>len(stab)*2**d:continue
        X=generators(J,mult)
        done=set()
        for B in ss:
            if len(B)*len(J)!=len(stab)*2**d:continue
            if any(act[g][a] not in B for g in X for a in B):continue
            vals=sorted({min(a^v for v in B) for a in A})
            for t in product(vals,repeat=len(X)):
                xs=[(g<<8)|(c[g]^a) for g,a in zip(X,t)]
                if any(all(x in S for x in xs) and B<=S for S in done):continue
                # Walk a transversal. Every relation must land in B.
                w={0:0}
                ls=[0]
                good=True
                for u in ls:
                    for x in xs:
                        z=op(u,x)
                        g=z>>8
                        if g not in w:
                            w[g]=z
                            ls.append(z)
                        elif (w[g]^z) not in B:
                            good=False
                            break
                    if not good:break
                if good:
                    H=frozenset(u^a for a in B for u in ls)
                    assert len(H)*8==len(E)
                    if H in done: continue
                    done.update(conjugate(op,H,x,y) for x,y in pairs if (op(op(x,xs[0]),y)>>8) in J
                                and all((op(op(x,h),y)>>8) in J for h in xs))
                    yield H

def characters(H):
    from math import lcm
    words,rows=relations(H,op)
    gs=generators(H,op)
    orders=[len(orbit([g],op)) for g in gs]
    n=lcm(*orders)
    rows=sorted(rows,key=lambda row:sum(x*x for x in row))
    limits=[range(0,n,n//k) for k in orders]
    for vals in product(*limits):
        def dot(w):
            return sum(a*b for a,b in zip(vals,w))%n
        if not any(dot(row) for row in rows):
            yield n,dict((x,dot(w)) for x,w in words.items())

def classes(E):
    classes=[]
    done=set()
    pairs=[(x,inv_at(0,x)) for x in E]
    for x in E:
        if x in done:continue
        C=frozenset(op(op(u,x),v) for u,v in pairs)
        done.update(C)
        tr=sum(1-2*((x>>i)&1) for i in range(8) if G[x>>8][i]==i)
        assert tr*len(C)%8==0
        classes.append((C,tr*len(C)//8))
    return sorted(classes,key=lambda t:-abs(t[1]))

def match(n,chi,checks):
    # n divides the exponent, with no odd factor except possibly 3.
    # Divide at primitive n-th roots by the cyclotomic polynomial.
    for S,k in checks:
        a=[0]*n
        a[0]=-k
        for h in S:a[chi[h]]+=1
        if n==1:
            if a[0]:return False
        elif n==3:
            if len(set(a))>1:return False
        else:
            assert n%2==0
            b=[a[i]-a[i+n//2] for i in range(n//2)]
            if n%3:
                assert n&(n-1)==0
                if any(b):return False
            else:
                m=n//6
                assert m&(m-1)==0
                if any(b[i]!=b[i+2*m] or b[i]+b[i+m] for i in range(m)):return False
    return True

def test(d,c,subs):
    E=[(g<<8)|(c[g]^a) for g in range(len(G)) for a in blocks[d]]
    H=frozenset(x for x in E if x>>8 in stab)
    conjH={conjugate(op,H,x,inv_at(0,x)) for x in E}
    cls=classes(E)
    assert match(2,{x:x&1 for x in H},[(C&H,k) for C,k in cls])
    if all(not (h&1) for h in H):return 'trivial',0,0
    count=tried=0
    for J in lifts(d,c,subs,E):
        count+=1
        if J in conjH:continue
        checks=[(C&J,k) for C,k in cls]
        if any(len(S)<abs(k) for S,k in checks):continue
        for n,chi in characters(J):
            tried+=1
            if match(n,chi,checks):
                gs=generators(J,op)
                witnesses.append([d,[c[g] for g in gens],n,[[g>>8,g&255,chi[g]] for g in gs]])
                return 'collision',count,tried
    return 'unique',count,tried

if __name__=='__main__':
    import sys
    witnesses=[]
    keep=[]
    for label in (15,23):
        init(label)
        subs=list(subgroups())
        print(label,len(G),len(subs))
        for d in (range(5) if label==15 else [4]):
            assert invariant(d)
            for c in cocycles(d):
                data=tuple(c[g] for g in gens)
                if label==23 and data!=(0,0):continue
                outcome,count,tried=test(d,c,subs)
                if outcome=='unique':keep.append((label,d,data))
                print(d,data,outcome,count,tried)
    assert keep==[(15,1,(0,0,85)),(15,1,(0,85,85)),(15,2,(0,51,0)),(15,4,(1,14,10)),(23,4,(0,0))]
    assert len(witnesses)==27
    if len(sys.argv)>1:
        with open(sys.argv[1],'w') as file:
            print('[',file=file)
            print(',\n'.join(json.dumps(w) for w in witnesses),file=file)
            print(']',file=file)
