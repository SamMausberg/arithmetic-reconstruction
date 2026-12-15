"""Enumerate all binary Taylor data relevant to both sides at levels 2 through 8."""
def test(n):
    size=1<<(n+1)
    mask=size-1
    low=mask>>1
    def product(a,b):
        v=0
        while b:
            if b&1:
                v^=a
            b>>=1
            a<<=1
        return v&mask
    mul=[[product(a,b) for b in range(size)] for a in range(size)]
    def ev(f,u):
        r=0
        for i in range(n,-1,-1):
            r=mul[r][u]^((f>>i)&1)
        return r
    def laws(h,f,level,both):
        vals=[ev(f,x-1) if x&1 else ev(h,x) for x in range(level+1)]
        for y in range(0,level+1,2):
            for x in range(level+1):
                if (vals[mul[x][y]&level]^mul[vals[x]][vals[y]])&level:
                    return False
                if both and (vals[x^y]^vals[x]^vals[y])&level:
                    return False
        return True
    left=set()
    right=set()
    for h in range(2,size,4):
        # S_n fixes the expansion at 1 modulo t^n. Multiplication ignores its top term.
        f=(1^h)&low
        if laws(h,f,low,True):
            left.add((h,f))
        # Independently try every expansion at 1. The pair (1+t,t) is a necessary test.
        for f in range(1<<n):
            if mul[f][h]==ev(h,6) and laws(h,f,mask,False):
                right.add((h,f))
    assert bool(left) and bool(right)
    assert (left<=right)==(n==2 or n%2==1)
    assert not left<=right or left==right
    print(n,len(left),len(right),len(left-right),len(right-left))
print("n joint next joint-only next-only")
for n in range(2,9):
    test(n)

