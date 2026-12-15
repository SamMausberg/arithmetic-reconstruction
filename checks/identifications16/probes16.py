"""Exact tests of inversion ambiguity, adaptive access, and rank-two separation.

Binary matrices are stored by columns packed in an integer. Enumeration checks
complete and reduced transcripts independently of the inverse-map argument.
"""
from collections import Counter, defaultdict
from itertools import product
if not __debug__:
    raise SystemExit("enable assertions")

def binary(n):
    r = range(1 << n)
    nz = list(r)[1:]
    def mat(cols): return sum(x << (i*n) for i,x in enumerate(cols))
    def cols(b): return [(b >> (i*n)) & ((1<<n)-1) for i in range(n)]
    def mv(b,x):
        y=0
        for c in cols(b):
            if x & 1: y ^= c
            x >>= 1
        return y
    def rank(b):
        a={}
        for x in cols(b):
            while x:
                j=x.bit_length()
                if j not in a:
                    a[j]=x
                    break
                x^=a[j]
        return len(a)
    I=mat(1<<i for i in range(n))
    def dot(x,y): return (x&y).bit_count()&1
    probes={(u,v):mat(u*((v>>i)&1) for i in range(n))
            for u in nz for v in nz if not dot(u,v)}
    ranks=[rank(b) for b in range(1<<(n*n))]
    tables={}
    reduced={}
    prescribed={}
    atoms={}
    invs={}
    signatures=defaultdict(set)
    for g in range(len(ranks)):
        if ranks[g]!=n: continue
        vals=[mv(g,x) for x in r]
        inverse=mat(vals.index(1<<i) for i in range(n))
        orbit=min(g,inverse)
        a=I^g
        d=ranks[a]
        answers={key:ranks[a^b] for key,b in probes.items()}
        transcript=(d,bytes(answers.values()))
        assert tables.setdefault(transcript,orbit)==orbit
        # Actual rank-increase answers on weights <=3 and transpose.
        def learn(dual):
            def inc(x,y): return answers[(y,x) if dual else (x,y)]>d
            def possible(x):
                return all(not inc(x,y) for y in nz if not dot(x,y))
            if d==n: return set(r)
            if d==n-1:
                answers3={x:possible(x) for x in nz if x.bit_count()<=3}
                normals=[y for y in nz if sum((not dot(x,y))!=z
                    for x,z in answers3.items())<=1]
                assert len(normals)==1
                return {x for x in r if not dot(x,normals[0])}
            low={v for v in nz if v.bit_count()<=2
                 and any(inc(x,v) for x in nz if not dot(x,v))}
            u,v=next((u,v) for u in low for v in low if (u^v) in low)
            return {0}|{x for x in nz if not inc(x,next(y for y in (u,v,u^v)
                                                             if not dot(x,y)))}
        U,W=learn(False),learn(True)
        assert U=={mv(a,x) for x in r}
        assert W=={v for v in r if all(not dot(x,v) for x in r if not mv(a,x))}
        basis=[]
        def append(x):
            if rank(mat(basis+[x]))>len(basis): basis.append(x)
        for x in sorted(U):
            if not mv(a,x): append(x)
        for x in sorted(U): append(x)
        pts=set(basis)|{u^w for u in basis for w in basis if u!=w}
        obs=tuple(answers[u,v] for u in sorted(pts) for v in sorted(W)
                  if v and not dot(u,v))
        key=(frozenset(U),frozenset(W),obs)
        assert reduced.setdefault(key,orbit)==orbit
        # Section 5, refined bounds. For every hidden map, drops must
        # generate the image and row spaces. Each nonzero eligible vector
        # and each nonzero eligible form has at least 2^(d-2) partners.
        down = [(x,y) for (x,y),dist in answers.items() if dist<d]
        assert set(x for x,y in down)==U-{0}
        assert set(y for x,y in down)==W-{0}
        if d>=2:
            assert all(4*cnt >= (1<<d) for cnt in Counter(x for x,y in down).values())
            assert all(4*cnt >= (1<<d) for cnt in Counter(y for x,y in down).values())
        if d==1:
            for x in nz:
                first=[v for v in nz if not dot(x,v)][:2]
                assert all(answers[x,v]<=1 for v in first)==(x in U)
                assert all(answers[v,x]<=1 for v in first)==(x in W)
        # Basis adapted to the kernel. Only sums with ONE fixed lift
        # are needed. Take a basis, not every form, at each tested point.
        free=[u for u in basis if mv(a,u)]
        slim=sorted(set(basis)|({free[0]^u for u in free[1:]} if free else set()))
        obs=[]
        for u in slim:
            subspace={0}
            for v in sorted(W):
                if v not in subspace and not dot(u,v):
                    obs.append(answers[u,v])
                    subspace|={v^z for z in subspace}
            assert subspace=={v for v in W if not dot(u,v)}
        assert len(obs)<=2*d*d
        brief=(frozenset(U),frozenset(W),tuple(obs))
        assert prescribed.setdefault(brief,orbit)==orbit
        # On each fixed U,W check separation of the signatures of
        # actually admissible F, up to their unavoidable inverses.
        sig=sum(1<<j for j,t in enumerate(answers.values()) if t<d)
        signatures[d,frozenset(U),frozenset(W)].add(sig)
        assert atoms.setdefault(sig,orbit)==orbit
        invs[g]=inverse

        if inverse!=g:
            # x and y are lifted to V. Give the rows of Y on V, killing K.
            x=next(x for x in nz if mv(a,mv(a,x)))
            y=mv(a,x)
            z=mv(a,y)
            assert z and z!=y
            kill=mv(a,z) not in (0,y,z,y^z)
            def test(i,j):
                return next(v for v in sorted(W) if dot(x,v)==i and dot(y,v)==j
                             and (not kill or not dot(z,v)))
            v,w=test(1,0),test(0,1)
            change=mat((y*dot(v,1<<i))^(z*dot(w,1<<i)) for i in range(n))
            assert ranks[change]==2 and ranks[I^change]==n
            assert ranks[a^change]==d-2 < ranks[inverse^I^change]
    assert tables.keys() and len(tables)==len(reduced)
    assert set(tables.values())==set(reduced.values())
    assert len(prescribed)==len(tables)==sum(len(group) for group in signatures.values())
    assert set(prescribed.values())==set(tables.values())
    for (d,_,_),group in signatures.items():
        words=list(group)
        for i,x in enumerate(words):
            for y in words[:i]:
                assert 16*(x^y).bit_count() >= 1 << (2*d)
    print(f"F2, n={n}: {len(prescribed)} reduced profiles. All drop frequencies and pairwise separation bounds passed.")
    # Check every positive inclusion by intersecting the incidence
    # bitsets. The other direction is the triangle inequality.
    labels=list(atoms.values())
    idx=[0]*len(probes)
    for j,mask in enumerate(atoms):
        z=mask
        while z:
            idx[(z&-z).bit_length()-1]|=1<<j
            z&=z-1
    count_pairs=0
    for mask,g in atoms.items():
        z=mask
        options=(1<<len(labels))-1
        while z:
            options&=idx[(z&-z).bit_length()-1]
            z&=z-1
        while options:
            h=labels[(options&-options).bit_length()-1]
            assert ranks[g^I]+min(ranks[g^h],ranks[invs[g]^h])==ranks[h^I]
            count_pairs+=1
            options&=options-1
    print(f"F2, n={n}: {len(atoms)} distinct drop sets, {count_pairs} inclusions, each a shortest path up to inversion.")
    count=ranks.count(n)
    print(f"F2, n={n}: {count} invertible, {len(probes)} swaps, {len(tables)} complete and adaptive profiles, {count-len(tables)} two-element inverse pairs split by the constructed test.")

def ternary():
    n=3
    vectors=list(product(range(3),repeat=n))
    I=sum(3**(n*i+i) for i in range(n))
    def decode(a): return [(a//3**j)%3 for j in range(n*n)]
    def determinant(b):
        a,c,e,d,f,g,h,i,j=b
        return (a*(f*j-g*i)-c*(d*j-g*h)+e*(d*i-f*h))%3
    def rank(a):
        if determinant(a): return 3
        for i,j in [(0,1),(0,2),(1,2)]:
            for b,c in [(0,1),(0,2),(1,2)]:
                if (a[3*i+b]*a[3*j+c]-a[3*i+c]*a[3*j+b])%3: return 2
        return int(any(a))
    probes={tuple(decode(I))}
    for u in vectors[1:]:
        for v in vectors[1:]:
            if sum(x*y for x,y in zip(u,v))%3==2: continue
            probes.add(tuple((int(i==j)+u[i]*v[j])%3 for i in range(3) for j in range(3)))
    # Partition refinement, discarding already resolved elements.
    mats=[decode(a) for a in range(3**9) if determinant(decode(a))]
    parts=[mats]
    for p in sorted(probes):
        if p==tuple(decode(I)): continue
        new=[]
        for part in parts:
            counts=defaultdict(list)
            for a in part:
                report=rank([(x-y)%3 for x,y in zip(a,p)]) < rank([(x-y)%3 for x,y in zip(a,decode(I))])
                counts[report].append(a)
            new.extend(b for b in counts.values() if len(b)>1)
        parts=new
        if not parts: break
    assert not parts
    print(f"F3, n=3: all {len(mats)} invertible matrices separated by strict decreases alone.")
if __name__=='__main__':
    binary(3)
    binary(4)
    ternary()
