def check_q(D,p,q):
    rows=[]
    for n in range(1,D+1):
        rows.append(('M',n,frozenset((f,i) for i in range(n) for f in (0,1) if f or i>=2)))
        if n<D:
            rows.append(('S',n,frozenset((f,i) for i in range(1,n+1) if i%p for f in (0,1) if f or i>=2)))
        rows.append(('C',n,frozenset((0,i) for i in range(2,n) if (i-1)%(q-1))))
    sets={r for letter,n,r in rows}
    J={r for r in sets if r!=frozenset().union(*(s for s in sets if s<r))}
    minima={r for r in J if not any(s<r for s in J)}
    if len(minima)==2:
        return len(J)
    assert len(minima)==3
    E=[r for r in J if sum(1 for s in minima if s<=r)==1]
    height={}
    for r in sorted(E,key=len):
        height[r]=1+max([height[s] for s in E if s<r]+[0])
    return len(J)-max(height.values())
def check_r(D,p,q):
    # Independent rank tests on the Taylor coefficients of P-X by direct substitution.
    # Use prime fields here. Inputs are polynomials modulo t^n.
    from itertools import product
    def multiply(a,b):
        return tuple(sum(a[i]*b[j-i] for i in range(j+1)) % q for j in range(len(a)))
    def add(a,b):
        return tuple((x+y)%q for x,y in zip(a,b))
    cols=[(a,d) for a in range(q) for d in range(D) if a or d>=2]
    def eval_errors(x):
        one=(1,)+(0,)*(D-1)
        z=(0,)+x[1:]
        ps=[one]
        for d in range(1,D):
            ps.append(multiply(ps[-1],z))
        return [ps[d] if a==x[0] else (0,)*D for a,d in cols]
    def rank_add(M,row):
        row=list(row)
        for j in range(len(row)):
            a=row[j]%q
            if not a:continue
            if j in M:
                row=[(x-a*y)%q for x,y in zip(row,M[j])]
            else:
                M[j]=[(x*pow(a,-1,q))%q for x in row]
                return True
        return False
    def subset(A,B):
        return all(not rank_add(dict(B),v) for v in A.values())
    def union(A,B):
        A=dict(A)
        for v in B.values():rank_add(A,v)
        return A
    Mrows={n:{} for n in range(2,D+1)}
    Srows={n:{} for n in range(2,D+1)}
    xs=list(product(range(q),repeat=D))
    Es={x:eval_errors(x) for x in xs}
    for x in xs:
        for y in xs[:q**(D-1)]:
            a,b,c,d=Es[x],Es[y],Es[add(x,y)],Es[multiply(x,y)]
            rS=[tuple((u-v-w)%q for u,v,w in zip(ux,va,wb)) for ux,va,wb in zip(c,a,b)]
            rM=[tuple((u-v-w)%q for u,v,w in zip(ux,multiply(va,y),multiply(wb,x))) for ux,va,wb in zip(d,a,b)]
            # Linearization is used only to verify the three inclusions
            # M_(n+1) implies S_2, M_2 not S_2, and S_n not M_2.
            for n in Mrows:
                for s,m in zip(list(zip(*rS))[:n],list(zip(*rM))[:n]):
                    rank_add(Srows[n],s)
                    rank_add(Mrows[n],m)
    assert not subset(Srows[2],Mrows[2])
    assert all(not subset(Mrows[2],S) for S in Srows.values())
    assert all(subset(Srows[2],Mrows[n]) for n in range(3,D+1))
tests=0
for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43):
    for e in range(1,5):
        for D in range(2,31):
            assert check_q(D,p,p**e)==D,(D,p,e)
            tests+=1
print("Q cases passed",tests)
for q,D in [(2,2),(2,3),(2,4),(2,5),(3,3),(3,4),(5,3)]:
    check_r(D,q,q)
    print("R rank check",q,D)
