"""Check the sharp degree example in the augmented complex over F2.

V consists of m-tuples whose sum is zero. Plane i has component i zero.
The intersection at S has basis e_i+e_b, where b is the last index outside S
and i runs over all other indices outside S. Each word indexes a tensor.
"""
from itertools import product,combinations
from checks import basis

def groups(m,d):
    indices=list(range(m))
    def outside(S):return [i for i in indices if i not in S]
    def cells(p):
        for S in combinations(indices,p):
            for word in product(outside(S)[:-1],repeat=d):
                yield S,word
    dims=[]
    ranks=[0]
    previous={}
    for p in range(m+1):
        current={term:i for i,term in enumerate(cells(p))}
        dims.append(len(current))
        def boundary():
            for S,word in current:
                col=0
                b=outside(S)[-1]
                for j in S:
                    T=tuple(i for i in S if i!=j)
                    # If the distinguished last index changes, e_i+e_b
                    # becomes the sum of two vectors in the new basis.
                    choices=[(x,b) if j>b else (x,) for x in word]
                    for new in product(*choices):
                        col ^= 1<<previous[T,new]
                yield col
        if p: ranks.append(len(basis(boundary())))
        previous=current
    ranks.append(0)
    return [a-ranks[j]-ranks[j+1] for j,a in enumerate(dims)]

if __name__=="__main__":
    for m in range(3,7):
        for d in range(1,m):
            h=groups(m,d)
            assert h==[int(i==m-1-d) for i in range(m+1)]
            print("F2, m =",m,"d =",d,"homology dimensions",h)
