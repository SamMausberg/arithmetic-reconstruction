"""Exhaust all optimal second orders, without using the spacer theorem.
Each matrix is a list of integer binary rows. Vertex labels follow the
alternating x,spacer,x,... reference order. Prefixes extend by insertion,
and an exact rank test is the only pruning. No fixed-order assumption.
"""
from itertools import combinations, product
from collections import Counter

def rank(A):
    piv={}
    for x in A:
        while x:
            if (k:=x.bit_length()) not in piv:
                piv[k]=x;break
            x^=piv[k]
    return len(piv)

def order_search(g,r):
    n=len(g)
    d=len(g)*2-1
    layer=[((),())]
    sizes=[]
    for i in range(d):
        nxt=[]
        e=1<<i
        back=0 if i%2 else sum(((g[i//2]>>j)&1)<<(j*2) for j in range(i//2))
        for order,A in layer:
            flip=back
            for pos in range(i,-1,-1):
                U=tuple(row|(((flip>>j)&1)<<i) for j,row in enumerate(A))
                for newrow in [flip,flip|e]:
                    B=U+(newrow,)
                    if rank(B)<=r:
                        p=order[:pos]+(i,)+order[pos:]
                        nxt.append((p,B))
                if pos:flip^=1<<order[pos-1]
        layer=nxt;sizes.append(len(layer))
    return layer,sizes

def expected(g):
    n=len(g)
    # Compute *all* min completions, no promised optimum.
    vals=[]
    for t in range(1<<n):
        a=[row^((t&(1<<i))) for i,row in enumerate(g)]
        vals.append((rank(a),a))
    low=min(c for c,a in vals)
    good=[a for c,a in vals if c==low]
    if any(sum(x!=y for x,y in zip(a,b))<3 for a,b in combinations(good,2)):return
    target=set()
    info=[]
    for A in good:
        if any(rank(A+[1<<i])==low for i in range(n)):return
        W=[(i,j) for i,j in combinations(range(n),2) if rank(A+[(1<<i)|(1<<j)])==low]
        if any(j!=i+1 for i,j in W):return
        if len(set(i for e in W for i in e))!=2*len(W):return
        if not W:return
        base=A[:]
        for i,j in W:
            z=(1<<i)|(1<<j)
            base[i]^=z;base[j]^=z
        if rank(base)!=low-len(W):return
        info.append(len(W))
        for selection in product([0,1,2],repeat=len(W)):
            P=list(range(2*n-1));Q=[0]*(2*n-1)
            for i,row in enumerate(base):Q[2*i]=sum((row>>j&1)<<(2*j) for j in range(n))
            for (i,j),k in zip(W,selection):
                x,s,y=2*i,2*i+1,2*j
                P[x:y+1]=[(x,s,y),(s,y,x),(y,x,s)][k]
                u,v=[(x,y),(x,s),(s,y)][k]
                Q[u]^=(1<<u)|(1<<v);Q[v]^=(1<<u)|(1<<v)
            target.add((tuple(P),tuple(Q)))
    assert len(target)==sum(3**m for m in info)
    return low,target,tuple(info)

def simple(n,edges):
    g=[0]*n
    for i,j in edges:
        g[i]^=1<<j;g[j]^=1<<i
    return g

def check(g,quiet=False):
    es=expected(g)
    if es is None:return
    low,target,info=es
    found,sizes=order_search(g,low)
    assert set(found)==target,(found,target)
    assert len(found)==len(target)
    if not quiet: print('n',len(g),'rank',low,'mismatches',info,'orders and diagonals',len(found),'peak candidate count',max(sizes),flush=True)
    return info,len(found),max(sizes)
def generic():
    count=Counter()
    for n in range(2,6):
        edges=list(combinations(range(n),2))
        for mask in range(1<<len(edges)):
            g=simple(n,[e for i,e in enumerate(edges) if mask>>i&1])
            if (r:=check(g,quiet=True)):count[n,r[0],r[1]]+=1
    print('All qualifying small graphs',dict(count),flush=True)
if __name__=='__main__':
    generic()
    check(simple(6,[(0,1),(2,3),(4,5)]))
    for n,es in [(5,[(2,3)]),(7,[(0,1),(3,4)]),(7,[(1,2),(5,6)]),(8,[(1,2),(4,5)])]:
        g=simple(n,list(combinations(range(n),2))+es)
        assert check(g)
