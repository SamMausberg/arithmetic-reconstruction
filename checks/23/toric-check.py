"""Finite independent checks for the upgraded homogeneous quadratic toric construction.

Run python3 -u toric-check.py. Pass --large for degree four at m=3 and
degree three at m=4. Enumerates the actual variables from triples.
A separate fibre induction tests quadratic generation without running
the proposed normalizer. The only dependencies are in the Python stdlib.
"""
from itertools import combinations_with_replacement,product
from math import comb
import sys


def variables(m):
    zero=(0,)*m
    letters=[(0,zero)]
    letters += [(0,tuple(int(i==j) for i in range(m))) for j in range(m)]
    letters += [(1,(1,)*j+(0,)*(m-j)) for j in range(m+1)]
    result=set()
    for triple in combinations_with_replacement(letters,3):
        b=sum(a[0] for a in triple)
        c=tuple(map(sum,zip(*(a[1] for a in triple))))
        C=sum(c)
        assert 3+(m-1)*b-C>=0
        ordinary={m*i+j for i in range(b+1) for j in range(C+1)}
        tags=range(m*b+C+1) if b>=2 or max(c)>1 else ordinary
        for t in tags: result.add((b,*c,t))
    return sorted(result)


def encode(v,radix):
    k=0
    for x in v:
        k=k*radix+x
    return k


def graph_check(m,last):
    # At degree d, support[total] records variables occurring in any
    # factorization. Vertices a and b share a monomial exactly when
    # b occurs in support[d-1][total-a]. Factorizations containing a
    # are connected by induction after a common a is cancelled.
    radix=6*m*last+1
    E=[encode(v,radix) for v in variables(m)]
    assert len(set(E))==len(E)
    support={a:1<<j for j,a in enumerate(E)}
    for d in range(2,last+1):
        previous=support
        support={}
        for i,a in enumerate(E):
            flag=1<<i
            for key in previous:
                s=key+a
                support[s]=support.get(s,0)|flag
        maxvertices=0
        if d>2:
            for total,U in support.items():
                maxvertices=max(maxvertices,U.bit_count())
                frontier=U&-U
                seen=frontier
                while seen!=U and frontier:
                    lowest=frontier&-frontier
                    frontier ^= lowest
                    i=lowest.bit_length()-1
                    new=previous[total-E[i]] & ~seen
                    seen |= new
                    frontier |= new
                assert seen==U,(m,d,total,U,seen)
        print(f'm={m} degree={d} variables={len(E):,} monomials={comb(len(E)+d-1,d):,} fibres={len(support):,} maximum graph size={maxvertices or "base"}',flush=True)


def marker_and_moves(m):
    basis=variables(m)
    U=set(basis)
    zero=(0,)*m
    unit=lambda i:tuple(int(i==j) for j in range(m))
    def add(x,y):return tuple(a+b for a,b in zip(x,y))
    def triple(b,c,t):
        key=(b,*c,t)
        assert key in U,key
        return key
    def step(x,y,u,v):
        assert x in U and y in U and u in U and v in U
        assert add(x,y)==add(u,v),(x,y,u,v)
    def survives(x):
        return x[0]<=1 and max(x[1:-1])<=1 and x[-1]==m*x[0]
    marker=(1,*((1,)*m),m)
    # All generator pairs. If either monomial survives, the two factors
    # each have squarefree colour profiles and total B at most one.
    # Enumerate just those B,c,T totals that could distinguish a pair.
    small=[x for x in U if x[0]<=1 and max(x[1:-1])<=1]
    pairs={}
    for x,y in combinations_with_replacement(small,2):
        b=x[0]+y[0]
        if b>1 or x[-1]+y[-1]!=m*b:continue
        record=add(x,y)
        if max(record[1:-1])>1:continue
        slot=pairs.setdefault(record,[0,0])
        slot[int(survives(x) and survives(y))]+=1
    mixed={k for k,(a,b) in pairs.items() if a and b}
    assert mixed=={marker},(m,mixed)
    H=triple(0,zero,0)
    R,S=[triple(1,zero,t) for t in (m,0)]
    X=[triple(0,unit(i),0) for i in range(m)]
    Y=[triple(0,unit(i),1) for i in range(m)]
    Q=[triple(2,zero,t) for t in range(2*m+1)]
    step(R,R,H,Q[2*m]);step(S,R,H,Q[m]);step(S,S,H,Q[0])
    for t in range(1,2*m+1):
        for i in range(m):step(Q[t],X[i],Q[t-1],Y[i])
    for i in range(m):
        c=add(unit(i),unit(i))
        T=[triple(1,c,t) for t in range(m+3)]
        for A,h in ((X[i],0),(Y[i],2)):
            L=triple(0,c,h)
            step(A,A,H,L)
            step(R,L,H,T[m+h]);step(S,L,H,T[h])
        for t in range(1,m+3):
            for j in range(m):step(T[t],X[j],T[t-1],Y[j])
    # Direct path of the unique squarefree marker from R prod X to S prod Y.
    def P(j,t):return triple(1,(1,)*j+(0,)*(m-j),t)
    for j in range(m):
        step(P(j,m),X[j],H,P(j+1,m))
        step(P(j,j),Y[j],H,P(j+1,j+1))
    assert P(m,m)==triple(1,(1,)*m,m)
    # Every other marker monomial contains a square, so convert its first
    # equal pair into a trigger. At the end the two repeated factors use
    # tag 2. Then check exact record conservation on arbitrary powers.
    for indices in combinations_with_replacement(range(m),m):
        if len(set(indices))==m:continue
        i=next(i for i in indices if indices.count(i)>=2)
        others=list(indices)
        others.remove(i);others.remove(i)
        c=add(unit(i),unit(i))
        def T(j):return triple(1,c,j)
        L=triple(0,c,0)
        step(X[i],X[i],H,L);step(R,L,H,T(m))
        for t,j in enumerate(others):step(T(m-t),X[j],T(m-t-1),Y[j])
        L=triple(0,c,2)
        step(S,L,H,T(2));step(Y[i],Y[i],H,L)
    print(f'm={m} unique visible fibre, marker products (zero, nonzero)={tuple(pairs[marker])}, all {comb(2*m-1,m):,} degree-m marker monomials and transfer recurrences passed.',flush=True)


def coefficient_check():
    # Four small directed circuit encodings with fan-out and complemented
    # copies. A marker for each incidence is counted twice across the
    # endpoint choices. Its two exponents are 1,1 iff the bits agree.
    for code in range(16):
        count=0
        expected=0
        for x,y in product((0,1),repeat=2):
            a=(code>>(x+2*y))&1
            b=x^a
            c=a&b
            expected+=c
            for r,p,q,u,v in product((0,1),repeat=5):
                # first local gate consumes x,y and sends a twice. second
                # consumes r and p and sends u. third consumes q and v.
                if u!=(r^p) or not(q&v):continue
                edges=((a,r),(a,q),(x,p),(u,v))
                signature=[(int(left==0)+int(right==1),int(left==1)+int(right==0)) for left,right in edges]
                count+=all(pair==(1,1) for pair in signature)
        assert count==expected
    print('16 binary truth tables with fan-out, all local assignments tested over integers.')


def walk_test(m):
    from math import factorial
    from itertools import permutations
    walks={}
    for seq in product(range(m), repeat=m-1):
        vertices=(0,*seq)
        if len(set(vertices))<m:continue
        mon=tuple(sorted(zip(vertices,(*seq,0))))
        walks[mon]=walks.get(mon,0)+1
    cycles={}
    for seq in permutations(range(m)):
        visited=set()
        w=0
        while w not in visited:
            visited.add(w)
            w=seq[w]
        if len(visited)==m:cycles[tuple(enumerate(seq))]=1
    assert walks==cycles and len(cycles)==factorial(m-1)
    print(f'm={m} all {m**(m-1):,} rooted walks checked, {len(cycles):,} squarefree terms equal directed cycles with multiplicity one.')


def state_test(m):
    Z=(0,)*m
    H=(0,Z)
    L=[H]+[(0,tuple(int(i==j) for i in range(m))) for j in range(m)]+[(1,(1,)*j+(0,)*(m-j)) for j in range(m+1)]
    def form(triple):
        c=tuple(map(sum,zip(*(c for b,c in triple))))
        b=sum(b for b,c in triple)
        T=set(range(m*b+sum(c)+1)) if (b>=2 or max(c)>1) else {m*i+j for i in range(b+1) for j in range(sum(c)+1)}
        return c,b,T
    samples=0
    for triple in combinations_with_replacement(L,3):
        c,b,tags=form(triple)
        if not b:continue
        i=next(i for i,(b,c) in enumerate(triple) if b)
        j=sum(triple[i][1])
        residual=triple[:i]+triple[i+1:]+(H,)
        c0,b0,T0=form(residual)
        for tag in tags:
            reserved=max(s for s in T0 if s<=tag)
            assert 0<=tag-reserved<=m+j
            samples+=1
    print(f'm={m} all {samples:,} state-bearing tagged triples admit the two-state transfer.')


if __name__=='__main__':
    large='--large' in sys.argv
    graph_check(3,4 if large else 3)
    if large:graph_check(4,3)
    for m in range(3,9):marker_and_moves(m)
    coefficient_check()
    for m in range(3,9):walk_test(m);state_test(m)
