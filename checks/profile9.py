"""Independent checks of minima for the rank(X^iY) sequence over F_2."""
import itertools as it

def rank(cols):
    pivots = {}
    for x in cols:
        while x:
            j = x.bit_length()-1
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)

def linmap(A,x):
    y = 0
    while x:
        j = x.bit_length()-1
        y ^= A[j]
        x ^= 1<<j
    return y

def prod(A,B):
    return tuple(linmap(A,x) for x in B)

def read(X,Y,n,minimal=False):
    A = Y
    profile = [rank(A)]
    for _ in range(n):
        A = prod(X,A)
        profile.append(rank(A))
    XY = prod(X,Y)
    defect = rank(Y+XY)-rank(Y)
    commutator = tuple(u^v for u,v in zip(XY,prod(Y,X)))
    comm = rank(commutator)
    shifted = Y
    for t in range(n):
        target = parameters(profile[t:])[2]
        measured = rank(shifted + prod(X,shifted)) - rank(shifted)
        assert target <= measured <= rank(commutator)
        if minimal:
            assert target == measured == rank(commutator)
        shifted = prod(X,shifted)
        commutator = prod(X,commutator)
    return profile,defect,comm

def parameters(r):
    d = [x-y for x,y in zip(r,r[1:])]
    h = r[-1]+sum(max(d[i:]) for i in range(len(d)))
    v = sum(max(0,y-x) for x,y in zip(d,d[1:]))
    return d,h,v

def construct(r):
    d,h,v = parameters(r)
    X = [1<<i for i in range(r[-1])]
    Y = X.copy()
    for j in range(1, max(d,default=0)+1):
        selected = [i for i,x in enumerate(d) if x>=j]
        length = 1+selected[-1]
        start = len(X)
        X += [0]+[1<<(start+i) for i in range(length-1)]
        Y += [0]*(length-len(selected))+[1<<(start+i) for i in selected]
    assert len(X)==len(Y)==h
    assert read(tuple(X),tuple(Y),len(r),minimal=True) == (r+[r[-1]],v,v),r

count=0
for n in range(4):
    matrices = list(it.product(range(1<<n), repeat=n))
    for X,Y in it.product(matrices,repeat=2):
        r,e,c = read(X,Y,n+1)
        d,h,v = parameters(r)
        assert h<=n and v<=e<=c
        count+=1
print('All binary pairs up to 3 dimensions:',count)
count=0
for n in range(9):
    for r in it.combinations_with_replacement(range(9),n+1):
        construct(list(reversed(r)))
        count+=1
print('All profiles with 1-9 entries between 0 and 8:',count)
