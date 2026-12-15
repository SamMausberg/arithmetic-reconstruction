"""Test the moment decoder and the sparse graph lift over small prime fields."""
from collections import defaultdict
from itertools import combinations, product
from random import Random

def rank_and_inverse(rows,p):
    # Track the row operations to obtain a left inverse after pivoting.
    n=len(rows[0])
    h=len(rows)
    a=[r+[int(i==j) for j in range(h)] for i,r in enumerate(rows)]
    for i in range(n):
        j=next(j for j in range(i,h) if a[j][i])
        a[i],a[j]=a[j],a[i]
        s=pow(a[i][i],-1,p)
        a[i]=[(s*x)%p for x in a[i]]
        for k in range(h):
            if i!=k and a[k][i]:
                a[k]=[(u-a[k][i]*v)%p for u,v in zip(a[k],a[i])]
    assert all(a[i][j]==int(i==j) for i in range(n) for j in range(n))
    return [r[n:] for r in a[:n]]

def decode(trials=120):
    rng=Random(714)
    for p in [2,3,5,7]:
        for _ in range(trials):
            m=rng.randrange(1,7)
            g=defaultdict(int)
            for j in range(1+rng.randrange(24)):
                a=tuple(rng.choice([0,1,2,5,8]) for i in range(m))
                g[a]=(g[a]+rng.randrange(1,p))%p
            g={a:c for a,c in g.items() if c}
            if not g: g={(0,)*m:1}
            def rep(a): return sum(1<<i for i,x in enumerate(a) if x>=2)
            marks=sorted({rep(a) for a in g})
            r=len(marks)
            tests=[s for s in range(1<<m) if s.bit_count()<=r.bit_length()-1]
            rows=[[int((s&t)==s) for t in marks] for s in tests]
            inverse=rank_and_inverse(rows,p)
            x=[rng.randrange(p) for i in range(m)]
            # Measure filtered polynomials at each requested substitution.
            got=0
            for row,t in zip(inverse,marks):
                u=[1 if (t>>i)&1 else xi for i,xi in enumerate(x)]
                vals=[]
                for s in tests:
                    c=0
                    for a,b in g.items():
                        if rep(a)&s==s:
                            for y,degree in zip(u,a): b=b*pow(y,degree,p)%p
                            c+=b
                    vals.append(c%p)
                term=sum(c*v for c,v in zip(row,vals))
                for i,xi in enumerate(x):
                    if (t>>i)&1: term*=xi
                got+=term
            direct=0
            for a,b in g.items():
                for xi,d in zip(x,a):
                    if d: b=b*xi%p
                direct+=b
            assert (direct-got)%p==0
        print(f'F_{p}: {trials} seeded samples, recovered multilinear evaluation in every case')

def graph_test(n=5):
    # Test the coefficient retained by maximal cycle degree. Check both alternating
    # classes directly for every cycle length used, then sum over dummy vertices.
    pairs=list(combinations(range(n),2))
    for d in range(n):
        # L=2, even positions mean selected.
        l=2*(d+1)
        opt=[t for t in combinations(range(2*l),l) if not any((i+1)%(2*l) in t for i in t)]
        assert opt==[tuple(range(0,2*l,2)),tuple(range(1,2*l,2))]
    for mask in range(1<<len(pairs)):
        edges=[e for j,e in enumerate(pairs) if (mask>>j)&1]
        for S in range(1<<n):
            possible=[(i,j) for i,j in edges if all((S>>v)&1 for v in (i,j))]
            value=sum((-1)**t.bit_count() for t in range(1<<len(possible)))
            expected=int(all((S&(1<<i))==0 or (S&(1<<j))==0 for i,j in edges))
            assert value==expected
    print(f'All {1<<len(pairs)} simple graphs on {n} labels, {1<<n} selections each: '
          'signed sum equals independence indicator')

def interpolation():
    # Test all supports for n=2,3 by enumerating cycles on labelled vertices.
    from itertools import permutations
    for n in [2,3]:
        tours=[]
        for t in permutations(range(1,n)):
            a=(0,)+t
            tours.append(sum(1<<(n*i+j) for i,j in zip(a,a[1:]+(0,))))
        for x in range(1<<(n*n)):
            if x.bit_count()>n: continue
            assert int(x in tours)==sum((t&x)==t for t in tours)
        print(f'{n} vertices: the promised values agree on all graphs of at most {n} edges')

if __name__=='__main__':
    decode()
    graph_test()
    interpolation()

