def partitions(n,lim):
    if n==0:
        yield ()
    for j in range(1,min(n,lim)+1):
        for rest in partitions(n-j,j):
            yield (j,)+rest

def rank(columns):
    basis={}
    for v in columns:
        while v:
            j=v.bit_length()
            if j not in basis:
                basis[j]=v
                break
            v ^= basis[j]
    return len(basis)

def jordan(cols,d,s):
    A=list(cols)
    n=d*s
    rs=[n]
    V=A
    while any(V):
        rs.append(rank(V))
        W=[]
        for v in V:
            w=0
            while v:
                b=v & -v
                w ^= A[b.bit_length()-1]
                v -= b
            W.append(w)
        V=W
    rs.extend([0,0])
    return {i for i in range(1,len(rs)-1) if rs[i-1]+rs[i+1]>2*rs[i]}

def full(d,h):
    seen=set()
    for s in range(1,h+1):
        n=d*s
        matrices=0
        mask=(1<<n)-1
        for blocks in partitions(d,d):
            N=[]
            for length in blocks:
                N.append(0)
                for j in range(length-1):
                    N.append(1<<(len(N)-1))
            for code in range(1<<((s-1)*d*d)):
                V=[N[i] | (((code>>(i*(n-d)))<<d) & mask) for i in range(d)]
                A=[(c<<(i*d)) & mask for i in range(s) for c in V]
                seen.update(jordan(A,d,s))
                matrices+=1
        S={m+(u-1)*j for u in range(1,s+1) for m in range(1,d+1) for j in range(1,m+1)}
        assert seen==S,(d,s,seen,S)
        print(d,s,matrices,sorted(seen),flush=True)

for d,h in [(2,5),(3,3),(4,2)]:
    full(d,h)
