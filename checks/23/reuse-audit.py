"""Small finite checks for homogeneous leading coefficients and one-anchor decoding."""
from itertools import product
from random import Random
from collections import Counter

rng=Random(223145)
Q=16


def mul(a,b):
    y=0
    while b:
        if b&1:y^=a
        b>>=1
        a<<=1
        if a&16:a^=0x13
    return y


T=[[mul(a,b) for b in range(Q)] for a in range(Q)]
inv=[0]+[T[a].index(1) for a in range(1,Q)]
sq=[T[a][a] for a in range(Q)]
def tr(a):
    x=sq[a]
    y=sq[x]
    return a^x^y^sq[y]
assert {tr(i) for i in range(Q)}=={0,1}


def fit(equations,n):
    piv={}
    for row in equations:
        while True:
            i=next((j for j,x in enumerate(row) if x),None)
            if i is None:break
            if i not in piv:
                piv[i]=[T[inv[row[i]]][x] for x in row]
                break
            row=[x^T[row[i]][y] for x,y in zip(row,piv[i])]
    j=next((i for i in range(n) if i not in piv),None)
    if j is None:return None
    v=[0]*n
    v[j]=1
    for i,row in reversed(sorted(piv.items())):
        for j in range(i+1,n):v[i]^=T[row[j]][v[j]]
    return v


def polyval(p,z):
    y=0
    for a in p[::-1]:y=T[z][y]^a
    return y


def quotient(A,B):
    q=[]
    while B and B[-1]==0:B.pop()
    if not B:return None
    while len(A)>=len(B):
        c=T[A[-1]][inv[B[-1]]]
        q.append(c)
        for j,t in enumerate(B):A[len(A)-len(B)+j]^=T[t][c]
        assert A.pop()==0
    return q[::-1] if not any(A) else None


def decode(symbols,d):
    pts=[(z,s) for z,s in enumerate(symbols) if s is not None]
    n=len(pts)
    if n<=d:return None
    e=(n-d-1)//2
    h=d+e+1
    rows=[]
    for z,s in pts:
        powers=[1]
        for _ in range(h-1):powers.append(T[powers[-1]][z])
        rows.append(powers+[T[x][s] for x in powers[:e+1]])
    v=fit(rows,h+e+1)
    if v is None:return None
    return quotient(v[:h],v[h:])


def decoder_tests():
    count=0
    for d in range(1,9):
        for _ in range(200):
            p=[rng.randrange(Q) for _ in range(d+1)]
            msg=[polyval(p,z) for z in range(Q)]
            n=rng.randint(d+1,Q)
            e=rng.randint(0,(n-d-1)//2)
            idx=rng.sample(range(Q),Q)
            for i in idx[n:]:msg[i]=None
            for i in idx[:e]:msg[i]^=rng.randrange(1,Q)
            q=decode(msg,d)
            assert q is not None and all(polyval(q,z)==polyval(p,z) for z in range(Q))
            count+=1
    print(f'Unique decoding with erasures passed {count:,} random corrupted words in F_16, degrees 1 through 8.')


def p2(X,u):
    a,b,w=u
    return T[(a^w if X&1 else 0)^(a if X&2 else 0)][b^w]^T[(a^w if X&4 else 0)^(a if X&8 else 0)][b]


def leading_tests():
    checks=0
    for X in range(16):
        for y in range(4):
            assert p2(X,(y&1,y>>1,1))==(X>>y)&1
        for _ in range(240):
            r=[rng.randrange(Q) for _ in range(3)]
            u=[rng.randrange(Q) for _ in range(3)]
            a=rng.randrange(1,Q)
            b=inv[sq[a]]
            S=[]
            for z in range(Q):
                R=T[b][p2(X,[x^T[a][T[z][v]] for x,v in zip(r,u)])]
                noise=rng.randrange(2)
                g=[noise^tr(T[R][psi]) for psi in range(Q)]
                for psi in rng.sample(range(Q),3):g[psi]^=1
                symbols=[beta for beta in range(Q) if abs(sum((-1)**(h^tr(T[beta][psi])) for psi,h in enumerate(g)))>=Q//2]
                assert symbols==[R]
                S.append(symbols[0])
            A=decode(S,2)
            assert A[2]==p2(X,u)
            checks+=1
    print(f'Trace characters, translated lines and top coefficient recovery passed {checks:,} cases in F_16.')


def curve_tests():
    vectors=[(i,j) for i in range(Q) for j in range(Q)]
    # The inverse formula for two samples guarantees pairwise independence.
    for a,b in product(range(1,Q),repeat=2):
        if a!=b:
            assert len({(T[x][a]^T[y][sq[a]],T[x][b]^T[y][sq[b]]) for x,y in vectors})==Q**2
    # At toy parameters keep more symbols than in the asymptotic proof.
    choices=[1]*157+[-1]*9+[0]*90
    rng.shuffle(choices)
    coeff=(rng.randrange(1,Q),rng.randrange(1,Q))
    def P(x,y):return T[x][coeff[0]]^T[y][coeff[1]]
    worst=1
    for target in [(0,1),(1,1)]:
        successes=0
        for (a,b),(c,d) in product(vectors,repeat=2):
            scores=[]
            for z in range(1,Q):
                x=target[0]^T[a][z]^T[c][sq[z]]
                y=target[1]^T[b][z]^T[d][sq[z]]
                scores.append(choices[Q*x+y])
            if sum(scores)>2:successes+=1
            if (a+2*b+c+3*d)%137==0:
                answers=[None]
                for z,s in enumerate(scores,1):
                    x=target[0]^T[a][z]^T[c][sq[z]]
                    y=target[1]^T[b][z]^T[d][sq[z]]
                    answers.append(P(x,y)^(s<0) if s!=0 else None)
                result=decode(answers,2)
                if sum(scores)>2:assert result and result[0]==P(*target)
        worst=min(worst,successes/Q**4)
    assert worst>.5
    print(f'Every nonzero sample pair is independent. Of 65,536 curves per target at least {worst:.2%} met the decoding margin in the toy corruption model.')


if __name__=='__main__':
    decoder_tests()
    leading_tests()
    curve_tests()
