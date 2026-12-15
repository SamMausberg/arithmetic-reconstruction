"""Independent finite checks for the revised arguments. Run from checks/."""
from pathlib import Path
from math import gcd, prod, comb
from itertools import product
import io, sys, runpy

def prime(n):
    return n > 1 and all(n % i for i in range(2,n))

def power_below(q,d):
    s=1
    while q*s<=d:
        s*=q
    return s

def cost():
    n=0
    for d in range(2,26):
        powers=[power_below(l,d) for l in range(2,d+1) if prime(l)]
        for q in [2,3,4,5,7,8,9,11,13,16,17,19,23,25]:
            s=power_below(q,d-1)
            if d>min(2*s,s+q-1):
                continue
            extra=(1<<len(powers)) if q>2 else 0
            goal=(1<<len(powers))-1+extra
            best=[0]+[10**10]*goal
            # Any other degree can be reduced to the product of the powers it covers.
            for mask in range(1<<len(powers)):
                f=prod(b for i,b in enumerate(powers) if mask>>i&1)
                for cover,length in [(mask,s+1),(mask|extra,2*s+1)]:
                    for u in range(goal+1):
                        best[u|cover]=min(best[u|cover],best[u]+length*f)
            assert best[goal]==(s+1)*sum(powers)+(min(2*s+1,s*min(powers)) if extra else 0)
            n+=1
    print('I. Minimum weighted covering costs:',n,'admissible cases.')

def orders():
    original=sys.stdin
    try:
        sys.stdin=io.StringIO()
        dec=runpy.run_path('04/decode.py')
    finally:
        sys.stdin=original
    n=0
    for line in Path('04/depths.txt').read_text().splitlines():
        q,D,*vs=line.split()
        q,D=int(q),int(D)
        data=[tuple(map(int,v.split(','))) for v in vs]
        for seed in range(24):
            below=dec['make_order'](data,D,seed)
            size=dec['recover'](below)[0]
            if size<D:
                char=min(x for x in range(2,size+1) if size%x==0)
            elif D==2:
                char=2
            else:
                J={i for i,r in enumerate(below) if len(r.difference(*(below[t] for t in r)))==1}
                lower=[r|{i} for i,r in enumerate(below)]
                atoms={i for i in J if not below[i]&J}
                pure={i for i in J if len(lower[i]&atoms)==1}
                endpoints={i for i in pure if not any(i in below[j] for j in pure)}
                assert len(endpoints)==2
                ub=[i for i,r in enumerate(lower) if endpoints<=r]
                join=min(ub,key=lambda i:len(lower[i]))
                assert all(join in lower[i] for i in ub)
                char=2+len((J-pure)&lower[join])
            assert (char,size)==(min(D,2 if q==4 else q),min(D,q))
            n+=1
    print('IV. Both entries of the truncated pair recovered from',n,'shuffled orders.')

def classes():
    n=0
    for m in range(2,55):
        for x in range(m):
            for s in range(1,3*m+1):
                possible=any((s*x-2*s*y)%m==0 for y in range(m))
                assert possible==(x%2==0 or s%(m & -m)==0)
                n+=1
    print('VI. Class criterion for cyclic groups:',n,'cases.')

def transitions():
    n=0
    for p in (2,3):
        for a,j,d,t in product((1,2),range(2,6),range(1,5),range(4)):
            if a>=j:
                continue
            z=p**(j+t)
            reductions={x%(p**j) for x in range(0,z,p**a) if (x*p**d)%z==0}
            assert len(reductions)==p**min(j-a,max(0,d-t))
            n+=1
    print('XIV. Reduction images of cyclic summands:',n,'cases.')

def conic():
    for p in (x for x in range(3,200,2) if prime(x)):
        def rank(d):
            if d<0:return 0
            if d<p:return comb(d+2,2)
            if d>2*p-2:return p*p
            l=2*p-2-d
            return p*p-comb(l+2,2)+min(p+1,2*l+1)
        H=[rank(j)-rank(j-p-1) for j in range(3*p-2)]
        assert sum(H)==p*p*(p+1)
        if p==3:
            assert H==[1,3,6,9,8,6,3]
        else:
            t=(p-3)//2
            assert H[-1]==1 and H[:t]==H[::-1][:t]
            assert sum(H[-t-1:])==sum(H[:t+1])+1
    print('XV. The end dimensions violate the Gorenstein bound for every odd prime below 200.')

def strata():
    lookup=runpy.run_path('16/strata.py',run_name='check_formula')['isotropic_count']
    for p in (3,5,7,11,13,17,19,23,29):
        T=[]
        for d in range(17):
            T.append(prod(p**j+1 for j in range(1,d+1))-sum(lookup(d,r,p)*T[d-2*r] for r in range(1,d//2+1)))
            m=d//2
            assert T[d]==p**(m*(m+1))*prod(p**j+1 for j in range(1,d+1,2))
    print('XVI. The product agrees with the incidence recurrence in 153 cases.')

def ranks():
    r=[int(line.split()[1]) for line in Path('18/ranks.txt').read_text().splitlines()[1:]]
    m=[v-(r[i-4] if i>=4 else 0) for i,v in enumerate(r)]
    counts=[sum(m[j:j+4]) for j in (0,4,8)]
    assert counts==[84,717,207] and sum(m)==1008
    index=sum(x*(i//4) for i,x in enumerate(m))
    assert index==1131 and 3*252+2*index==3018
    print('XVIII. Multiplicities',counts,'index length',index,'discriminant exponent',3*252+2*index)

if __name__=='__main__':
    cost()
    orders()
    classes()
    transitions()
    conic()
    strata()
    ranks()
