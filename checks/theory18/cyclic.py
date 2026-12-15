"""Independent small-ring tests for depth18.tex. Run with python3 check.py.

Coordinates are Z/p^n-linear, including in the unramified quadratic cases.
Check both the transfer recursion and the original finite cyclic equations,
whose matrices use only multiplication by E and semilinear Frobenius.
No search over power-series isomorphisms is assumed.
"""
from math import ceil

def eliminate(rows, p, n):
    """Sparse row operations over Z/p^n. Return pivot variable and normalized row."""
    q = p**n
    work = [dict(r) for r in rows if r]
    piv = []
    for v in range(n):
        power = p**v
        while work:
            # Use the sparsest row containing an entry of this valuation.
            good = [(len(row),i,j) for i,row in enumerate(work)
                    for j in [next((j for j,a in row.items() if a%(power*p)),None)]
                    if j is not None]
            if not good: break
            _,i,j = min(good)
            row = work.pop(i)
            inv = pow(row[j]//power,-1,q)
            row = {h:a*inv%q for h,a in row.items()}
            assert row[j]==power and all(a%power==0 for a in row.values())
            piv.append((j,v,{h:a//power for h,a in row.items() if h!=j}))
            for r in work:
                if j not in r: continue
                assert r[j]%power==0
                k=r[j]//power
                for h,a in row.items():
                    w=(r.get(h,0)-k*a)%q
                    if w: r[h]=w
                    else: r.pop(h,None)
    assert not any(work)
    return piv

def kernel(rows, variables, p, n):
    """Back substitute each free variable and each pivot annihilator in turn."""
    q=p**n
    val={j:n for j in range(variables)}
    piv=eliminate(rows,p,n)
    for j,v,_ in piv: val[j]=v
    for i,vi in val.items():
        if vi==0: continue
        x={i:p**(n-vi)}
        for j,v,row in reversed(piv):
            a=(x.get(j,0)-sum(a*x.get(h,0) for h,a in row.items()))%q
            if a: x[j]=a
            else: x.pop(j,None)
        assert all(sum(a*x.get(j,0) for j,a in r.items())%q==0 for r in rows)
        yield x

def length(gens,p,n):
    return sum(n-v for j,v,row in eliminate(gens,p,n))

def transpose(cols):
    rows={}
    for j,col in enumerate(cols):
        for h,a in col.items(): rows.setdefault(h,{})[j]=a
    return rows

def apply(cols,x,q):
    y={}
    for j,a in x.items():
        for h,b in cols[j].items():
            y[h]=(y.get(h,0)+a*b)%q
    return {h:a for h,a in y.items() if a}

def check(p,n,coeffs,f=1,extra=0):
    # f=2 uses t^2+t+1=0 for p=2 and t^2+1=0 for p=3.
    # In both cases t maps to its conjugate under Witt Frobenius.
    q=p**n
    e=len(coeffs)-1
    a=e//(p-1)
    b=a+1+extra
    s=n*e+b
    F=f*s
    N=n*F
    delta=int(p==2)
    assert f==1 or (f==2 and p in (2,3))
    def C(x):
        if type(x)==int: x=(x,0)
        return tuple(z%q for z in x)
    def mul(x,y):
        u,v=C(x); w,z=C(y)
        return C((u*w-v*z,u*z+v*w-delta*v*z))
    def inv(x):
        u,v=C(x)
        star=C((u-delta*v,-v))
        ab=mul(x,star)
        assert ab[1]==0
        return mul(star,pow(ab[0],-1,q))
    def prod(A,B):
        out={}
        for j,x in A.items():
            for h,y in B.items():
                u,v=mul(x,y)
                w,z=out.get(h+j,(0,0))
                out[h+j]=C((u+w,v+z))
        return {h:x for h,x in out.items() if any(x)}
    E={j:C(x) for j,x in enumerate(coeffs)}
    assert E[0]==C(p) and all(x%p==0 for j in range(e) for x in E[j])
    # Exact Laurent inverse, verified by multiplication.
    G={-e:inv(E[e])}
    tail=prod({h:mul(-1,x) for h,x in E.items() if h!=e},G)
    Ei={}
    for _ in range(n):
        for j,(u,v) in G.items():
            w,z=Ei.get(j,(0,0))
            Ei[j]=C((u+w,v+z))
        G=prod(G,tail)
    assert prod(E,Ei)=={0:C(1)}
    # Compute exact inverse products directly. Check the stated lifetime
    # bound before and after adjoining each extra Eisenstein denominator.
    invD={0:C(1)}
    for j in range(5):
        sigEi={}
        for h,(u,v) in Ei.items():
            if j%2: u,v=u-delta*v,-v
            sigEi[h*p**j]=C((u,v))
        new=prod(invD,sigEi)
        for i in range(n):
            gain=p**j*b-e*((p**j-1)//(p-1))
            shift=p**j*((n-i)*e+b)
            for factor in (invD,new):
                least=min(h for h,x in factor.items() if any(mul(p**i,x)))
                assert least+shift>=gain
                if factor is new:
                    assert least+shift==gain
                    assert any(mul(p**i,factor[least]))
                    assert not any(mul(p**(i+1),factor[least]))
        invD=new
    def col(j,mult,sigma=False,depth=s):
        d,h=divmod(j,f)
        unit=1 if h==0 else ((-delta,-1) if sigma else (0,1))
        start=p*d if sigma else d
        return {f*(start+r)+i:z for r,x in mult.items() if start+r<depth
                for i,z in enumerate(mul(unit,x)[:f]) if z}
    def power_signature(P):
        return tuple(tuple(sorted(x.items())) for x in P)
    Ecols=[col(j,E) for j in range(F)]
    transfer=[col(j,Ei,True) for j in range(F)]
    P=[{h:x for h,x in y.items() if h>=0} for y in transfer]
    powers=[]
    seen={}
    power=[{j:1} for j in range(F)]
    while power_signature(power) not in seen:
        seen[power_signature(power)]=len(powers)
        powers.append(power)
        power=[apply(P,x,q) for x in power]
        assert len(powers)<500
    start=seen[power_signature(power)]
    period=len(powers)-start
    L=ceil((start+1)/period)*period
    def at(i):
        return powers[i if i<start else start+(i-start)%period]
    assert at(L-1)==at(2*L-1)
    def ell(x): return length(x,p,n)
    def same(A,B):
        return ell(A)==ell(B)==ell(A+B)
    def reduce_K(c,H):
        # y is integral mod u^s, T(y),...,T^H(y) must have no negative
        # or sub-c terms. T^H(y) must vanish mod u^s.
        bad=[{j:1} for j in range(f*c)]
        for i in range(H):
            rows=transpose([apply(transfer,z,q) for z in at(i)])
            bad.extend(row for j,row in rows.items() if j<c*f)
        bad.extend(transpose(at(H)).values())
        return [apply(Ecols,x,q) for x in kernel(bad,F,p,n)]
    def cyclic(c,m,depth,lam=1):
        # Original equations on m coordinates with z truncated to s.
        # No division by E or projected transfer in this system.
        W=depth*f
        rows=[{} for _ in range(m*W)]
        def add(i,j,x):
            a=(rows[i].get(j,0)+x)%q
            if a: rows[i][j]=a
            else: rows[i].pop(j,None)
        for j in range(F): add(j,j,-1)
        for j in range(W):
            ec=col(j,E,False,depth)
            sc=col(j,{0:1},True,depth)
            for i in range(m):
                v=F+i*W+j
                if j<c*f: rows.append({v:1})
                for h,x in ec.items(): add(i*W+h,v,x)
                for h,x in sc.items(): add(((i+1)%m)*W+h,v,-x*lam)
        return [{h:x for h,x in z.items() if h<F} for z in kernel(rows,F+m*W,p,n)]
    def monomials(cuts):
        return [{j:p**i} for i,r in enumerate(cuts) for j in range(f*r,F)]
    cuts=[(n-i)*e+b for i in range(n)]
    mins=[max(b,ceil(r/p)) for r in cuts]
    I=monomials(cuts)
    B=monomials(mins)
    J=[apply(Ecols,x,q) for x in B]
    assert N-ell(I)==f*sum(cuts)
    assert N-ell(J)==f*(n*e+sum(mins))
    assert ell(I+J)==ell(J)
    if n>1: assert ell(I)<ell(J)
    Csets={}
    for c in (0,b):
        H=n*(s-c)
        Csets[c]=A=reduce_K(c,H)
        assert same(A,reduce_K(c,H+1))
        assert same(A,reduce_K(c,L-1))
        assert same(A,cyclic(c,2*L,s))
        assert same(A,cyclic(c,2*L,s+2))
        # Check the resulting submodule is a sigma-stable ideal.
        for op in ([col(j,{0:1},True) for j in range(F)],
                   [col(j,{1:1}) for j in range(F)],
                   [col(j,{0:(0,1) if f==2 else 1}) for j in range(F)]):
            assert ell(A+[apply(op,x,q) for x in A])==ell(A)
    C0,Cb=Csets[0],Csets[b]
    assert ell(Cb+J)==ell(Cb) and ell(C0+Cb)==ell(C0)
    # Independent correction test on nonfree height-one ideals M_d=(p,u^d)
    # with Phi inclusion and Psi multiplication by E. E*M_d lies in
    # sigma^*M_d exactly as needed for d <= floor(e/(p-1)).
    def nonfree(d,r,A,precision):
        # Target N=(p,u^r) mod AN, represented in S_n/u^(s+r).
        # AN contains u^(s+r), so no terms needed beyond this.
        end=f*(s+r)
        def shift(y,k=0,v=1):
            return {h+k*f:x*v%q for h,x in y.items() if h+k*f<end and x*v%q}
        def block(y,i): return {h+i*end:x for h,x in y.items()}
        basis=[{j:1 if j>=r*f else p} for j in range(end)]
        frob=[col(j,{0:1},True,s+r) for j in range(end)]
        ideal=A+[{j:1} for j in range(F,end)]
        idealN=[shift(x,0,p) for x in ideal]+[shift(x,r) for x in ideal]
        equations=[{} for _ in range(4*end)]
        def impose(i,j,y):
            for h,x in y.items():
                row=equations[i*end+h]
                row[j]=(row.get(j,0)+x)%q
                if row[j]==0: del row[j]
        # y1,y2 are the images of p and u^d. Impose both relations
        # p^(n-1)y1=0, u^d*y1=p*y2 and both Frobenius equations.
        for j,y in enumerate(basis):
            sy=apply(frob,y,q)
            impose(0,j,shift(y,0,p**(n-1)))
            impose(1,j,shift(y,d))
            impose(1,end+j,shift(y,0,-p))
            impose(2,j,y)
            impose(2,j,shift(sy,0,-1))
            impose(3,end+j,sy)
            impose(3,end+j,shift(y,(p-1)*d,-1))
        var=2*end
        for i in range(4):
            for y in idealN:
                if y:
                    impose(i,var,y)
                    var+=1
        Y=[dict(block(y,i)) for i in range(2) for y in basis]
        images=[apply(Y,{j:x for j,x in z.items() if j<2*end},q)
                for z in kernel(equations,var,p,n)]
        red=[block(shift(y,precision),i) for i in range(2) for y in basis]
        # Integral morphisms are scalar multiplication by lambda, since
        # after inverting u the fixed scalars in this Laurent ring are
        # Z/p^n. For d<r precisely the multiples of p map M_d into N.
        lam=1 if d>=r else p
        direct=block(shift({0:1},0,p*lam),0)
        direct.update(block(shift({0:1},d,lam),1))
        assert same(images+red,[direct]+red),(d,r,precision)
        if precision==b:
            assert ell(images+red)-ell(red)==n-int(d<r)
        return 1
    checks=0
    if n>1 and a>0:
        for d in range(a+1):
            for r in range(a+1):
                for X,prec in (([],b),(I,b),(J,b),(Cb,b),(C0,1)):
                    checks+=nonfree(d,r,X,prec)
    rank2=cyclic(0,1,s+2)
    if not extra:
        for i,r in enumerate(cuts):
            test=[{f*(r-1):p**i}]
            assert ell(C0+test)>ell(C0)
            if f==1 and coeffs==[p]+[0]*(e-1)+[1]:
                assert ell(rank2+test)>ell(rank2)
    lengths=[(N-ell(X))//f for X in [I,J,Cb,C0]]
    print(f'p={p} f={f} n={n} E={coeffs!s:<25} b={b} s={s:2} P=({start},{period}) L={L:2} lengths={lengths} rank2 extra F_p length={ell(rank2)-ell(C0)}')
    if checks: print(f'  {checks} direct Hom image checks on (p,u^d) to (p,u^r) passed.')
    if p==2 and f==1 and n==3 and coeffs==[2,0,0,1] and b==4:
        z={8:1,7:6,5:6,4:4}
        uz={j+1:v for j,v in z.items()}
        sigz={2*j:v for j,v in z.items() if 2*j<s}
        assert ell(C0+[z])>ell(C0)
        assert ell(C0+[uz])==ell(C0)
        assert ell(I+[sigz])==ell(I)
        assert apply(Ecols,{6:1,5:6,3:4},q)==uz
        y1=apply(transfer,{6:1,5:6,3:4},q)
        assert y1=={9:1,7:6,6:6,4:4} and ell(B+[y1])==ell(B)
        def obstruction(A,D):
            return (A.get(2,0)-A.get(5,0)+2*A.get(8,0)+4*A.get(11,0)+D.get(4,0))%8
        for j in range(s):
            # Each column of the original two-cycle lies in the kernel.
            negsigma={2*j:7}
            assert obstruction(Ecols[j],negsigma)==0
            assert obstruction(negsigma,Ecols[j])==0
        assert obstruction(z,{})==4
        cyc=cyclic(0,2,s)
        assert ell(cyc+[z])>ell(cyc)
        for lam in (1,3,5,7):
            x={7:(6-lam)%8,5:(7-2*lam)%8,4:(6-2*lam)%8,2:4}
            ex=apply(Ecols,x,q)
            lhs={i:(ex.get(i,0)-lam*(x.get(i//2,0) if i%2==0 else 0))%8 for i in range(s)}
            assert {i:v for i,v in lhs.items() if v}==z
            scalar=cyclic(0,1,s+2,lam)
            assert ell(scalar+C0+[z])==ell(scalar)
        # The previous failure is restricted to the F_z,F_0 family.
        # A different pair of rank-two matrices does distinguish the ideal.
        sw={0:C(1)}
        for j in (1,2):  # further factors are 1 mod u^13
            sw=prod(sw,{0:C(1),5*2**j:C(1),4*2**j:C(6),2*2**j:C(4)})
        def diagonal_obstruction(A):
            return (A.get(6,0)+2*A.get(9,0)+4*A.get(12,0))%8
        for j in range(s):
            diff=dict(Ecols[j])
            diff[2*j]=(diff.get(2*j,0)-1)%8
            assert diagonal_obstruction(diff)==0
        assert sw[8]==C(2)
        for a0 in (1,3,5,7):
            rhs={j+1:x[0] for j,x in sw.items() if j+1<s}
            rhs[1]=(1-a0)%8
            assert diagonal_obstruction(rhs)==4
            assert ell(rank2+[rhs])>ell(rank2)
        print('  A separate rank-two diagonal perturbation detects z, also by a residual coefficient of 4 mod 8.')
        print('  Scalar unit twists all miss C_0+(z). The two-cycle separates z by a residual coefficient of 4 mod 8.')
    if p==3 and f==1 and n==3 and coeffs==[3,1] and b==1:
        z={2:1,1:21}
        assert apply(Ecols,{1:1,0:18},q)==z
        assert ell(C0+[z])>ell(C0)
        H=cyclic(0,2,s)
        assert ell(H+[z])>ell(H)
        assert ell(cyclic(b,1,s)+[{j+r:v for j,v in z.items() if j+r<s} for r in range(s)])==ell(cyclic(b,1,s))
        print('  Q=(1) misses (u^2-6u,u^4). The two-cycle detects it.')
    if p==2 and f==1 and n==3 and coeffs==[2,0,1] and b==3:
        z1=apply(Ecols,{4:1,3:2},q)
        z2=apply(Ecols,{3:2,2:4},q)
        assert apply(transfer,{4:1,3:2},q)=={6:1}
        assert apply(transfer,{3:2,2:4},q)=={4:2}
        assert ell(J+[z1])>ell(J) and ell(Cb+[z1])==ell(Cb)
        assert ell(Cb+[z2])>ell(Cb) and ell(C0+[z2])==ell(C0)
        assert all(a>b for a,b in zip(lengths,lengths[1:]))
        print(f"  z1={z1}, z2={z2} as sparse coefficients by degree. Both strict witnesses verified.")

    return checks

if __name__=='__main__':
    total=cases=0
    print('P=(preperiod,period), lengths are Witt colengths of I_b,J_b,C_b,C_0.')
    print('rank2 extra F_p length counts excess log_p size of scalar-soluble z over C_0 modulo u^s.')
    for case in [
        (2,1,[2,1]),(2,2,[2,1]),(2,3,[2,0,1]),(2,3,[2,2,1]),
        (2,2,[2,0,1],1,2),(2,2,[2,0,0,1]),(2,3,[2,0,0,1]),(3,3,[3,1]),
        (3,1,[3,1]),(3,2,[3,1]),(3,2,[3,0,1]),(3,2,[3,0,0,1]),
        (3,1,[3,0,2]),(3,2,[3,3,2]),(5,2,[5,0,1]),
        (2,2,[2,(2,2),(0,1)],2),(2,3,[2,(0,2),(1,1)],2),
        (3,2,[3,(0,3),(1,1)],2),
    ]:
        total+=check(*case)
        cases+=1
    print(f'PASS. {cases} parameter sets, {4*cases} cyclic comparisons at s and s+2, {total} Hom image checks.')
    print('Lifetime bounds verified by direct Laurent multiplication through D_5 for each p-layer.')
