"""Field test over F2. Compute the whole face differential without the cup proof.
On an ordered face S take as basis e_i-e_min for i in S other than min.
Changing the anchor adds a common vector to each basis vector. In any
wedge only one occurrence of that vector can survive.
"""
from itertools import combinations, product

def extend(A,s,t):
    yield A
    if s[0]!=t[0]:
        for i in range(len(A)):
            yield (s[0],)+A[:i]+A[i+1:]
def cells(k,a,b):
    for n in range(1,k+1):
        yield [(s,u,v) for s in combinations(range(k),n)
               for u in combinations(s[1:],a) for v in combinations(s[1:],b)]
def matrix(k,src,dst):
    out={row:j for j,row in enumerate(dst)}
    for s,u,v in src:
        c=0
        for i in range(k):
            if i in s:continue
            t=tuple(sorted(s+(i,)))
            for p,q in product(extend(u,s,t),extend(v,s,t)):
                c^=1<<out[t,p,q]
        yield c
def rank(cols):
    piv={}
    for x in cols:
        while x:
            j=x.bit_length()-1
            if j not in piv:
                piv[j]=x; break
            x^=piv[j]
    return len(piv)
def mult(cols,x):
    y=0
    while x:
        i=x.bit_length()-1
        y^=cols[i]
        x^=1<<i
    return y

total=0
for k in range(3,7):
    count=0; top=0
    for a,b in product(range(k),repeat=2):
        C=list(cells(k,a,b))
        M=[list(matrix(k,X,Y)) for X,Y in zip(C,C[1:])]
        for X,Y in zip(M,M[1:]):assert all(not mult(Y,x) for x in X)
        ranks=[0]+[rank(d) for d in M]+[0]
        H=[len(X)-ranks[i]-ranks[i+1] for i,X in enumerate(C)]
        assert H[:-1]==[int(i==a+b) for i in range(k-1)]
        top+=H[-1]
        count+=sum(map(len,C))
    total+=k*k
    print(k,'labels,',k*k,'ordered powers,',count,'basis elements, total top dimension',top)
print(total,'products checked')
