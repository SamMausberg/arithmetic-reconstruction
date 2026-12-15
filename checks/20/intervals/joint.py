"""Exhaust the one-step pair potential for all Boolean subspaces on three bits."""
from checks import basis, space, dot, combinations, Counter
from functools import lru_cache

@lru_cache(None)
def length(W,z):
    B=basis(W)
    for d in range(1,4):
        for T in combinations(B,d):
            x=255
            for t in T:x &= t
            if dot(x,z):return d
    raise AssertionError

def main():
    A=space([255,170,204,240])
    spaces={A}
    for _ in range(4):
        spaces|={space(basis(W)+(a,)) for W in spaces for a in range(256)}
    pairs=0
    independent=0
    for W in spaces:
        tests=[z for z in range(1,256) if length(W,z)>1]
        if len(tests)<2:continue
        counts=Counter(u&v for u in W for v in W)
        growth={w:space(basis(W)+(w,)) for w in counts}
        for z,t in combinations(tests,2):
            def value(Z):
                d=[length(Z,j) for j in [z,t,z^t]]
                return 0 if min(d)<2 else 16**(sum(d)-6)
            expected=sum(counts[x]*value(y) for x,y in growth.items())
            assert 16*expected <= 7*len(W)**2*value(W)
            pairs+=1
            # When survival and rank drop on a subspace of affine functions
            # force a partner, check the corresponding pair directly.
        for z in tests:
            S=[1<<j for j in range(8) if z>>j&1]
            aff=space(x&z for x in A)
            nonconstant=aff-{0,z}
            partner=any(length(W,t)>1 for t in nonconstant)
            B=basis(W)
            q=len(basis(sum(dot(z,u&v)<<i for i,v in enumerate(B)) for u in B))
            if q<len(basis(aff))-1:
                assert partner
                independent+=1
    print("All",pairs,"pairs of surviving tests in the 3-bit enumeration obey the 7/16 contraction.")
    print("A nonconstant affine partner was found in each of",independent,"cases of insufficient rank.")
if __name__=='__main__':main()
