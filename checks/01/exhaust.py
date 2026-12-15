"""Exhaust all field exponents and nilpotent polynomials by the dual-rank test.
Prime base fields only. No external packages. All dimensions are over F_p.
"""
from itertools import product
from math import comb, lcm
from functools import cache

def period(d):
    return lcm(*range(1, d + 1))

def monomials(D):
    return [(i, j-i) for j in range(D) for i in range(j+1)]

def obstructions(c, D, p, basis):
    add, mul = {}, {}
    for i in range(1,D):
        for j in range(1,i):
            add[j,i-j] = c[i]*comb(i,j) % p
        for j in range(1,D-i):
            mul[i,j] = ((c[i] if i==j else 0) - c[i]*c[j]) % p
    return [tuple(g.get(m,0) for m in basis) for g in (add,mul)]

def binary_rank_at_most(x, shifts, d):
    piv = {}
    for shift in shifts:
        v = sum(((x >> s) & 1) << j for j,s in shift)
        while v:
            r = v.bit_length()
            if r not in piv:
                piv[r] = v
                if len(piv)>d:
                    return False
                break
            v ^= piv[r]
    return True

def rank_at_most(w, shifts, d, p):
    piv = {}
    for shift in shifts:
        v = [w[s] for _,s in shift]
        for k,b in enumerate(v):
            if not b:
                continue
            if k not in piv:
                a = pow(b,-1,p)
                piv[k] = [(x*a)%p for x in v]+[0]*(len(w)-len(v))
                if len(piv)>d:
                    return False
                break
            v[:] = [(x-b*y)%p for x,y in zip(v,piv[k])]
    return True

@cache
def valid_g(g,D,p):
    if not any(g):
        return True
    basis = monomials(D)
    pos = {m:i for i,m in enumerate(basis)}
    shifts = [[(j,pos[a+c,b+d]) for j,(c,d) in enumerate(basis) if a+b+c+d<D] for a,b in basis]
    n = len(basis)
    if p==2:
        h = sum(x<<j for j,x in enumerate(g))
        for x in range(1,1<<n):
            if (x & h).bit_count() & 1 and binary_rank_at_most(x,shifts,D):
                return False
    else:
        for w in product(range(p),repeat=n):
            if sum(x*y for x,y in zip(w,g))%p and rank_at_most(w,shifts,D,p):
                return False
    return True

def classify(p,D):
    basis=monomials(D)
    laws=set()
    for cs in product(range(p), repeat=D-1):
        c=(0,)+cs
        good=[a for a in range(period(D)) if all((i-p**(a%f))%(p**f-1)==0
              for i in range(1,D) if c[i] for f in range(1,D//(i+1)+1))]
        if good and all(valid_g(g,D,p) for g in obstructions(c,D,p,basis)):
            laws.update((a,c) for a in good)
    return laws

def shape(q,d):
    h=1
    while q**h<d:
        h+=1
    s=q**(h-1)
    Q=max(i for i in range(2,d+1) if period(i)>period(i-1))
    return h,s,Q

def formula(q,d,D):
    h,s,Q = shape(q,d)
    assert D>=max(h*d,2*s+1)
    L=period(d)
    return L+sum(L//period(min(d,D//(q**j+1))) for j in range(h))

def possible_global(q,d):
    L=period(d)
    h,s,Q=shape(q,d)
    return {(a,(0,)*d) for a in range(L)} | {
           (j%L,tuple(int(i==q**j) for i in range(d))) for j in range(h)}

def main():
    print("p,D,total,restrictions_to_d_2_through_D,nonzero_nilpotent_polynomials_low_degree_first")
    for p,top in [(2,6),(3,4),(5,3)]:
        for D in range(2,top+1):
            laws=classify(p,D)
            counts=[]
            for d in range(2,D+1):
                h,s,Q=shape(p,d)
                image={(a%period(d),c[:d]) for a,c in laws}
                counts.append(len(image))
                if D>=max(h*d,2*s+1):
                    assert len(image)==formula(p,d,D)
                all_power=possible_global(p,d)
                assert image>=all_power
                assert (image==all_power)==(D>=(s+1)*Q)
            pats=sorted({''.join(map(str,c[1:])) for _,c in laws if any(c)})
            print(p,D,len(laws),'/'.join(map(str,counts)),' '.join(pats),sep=',',flush=True)
if __name__=="__main__":
    main()
