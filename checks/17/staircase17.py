from collections import Counter
stats=Counter()
for m in range(201):
    H=max(0,(m-1)//2)
    N=lambda s:(s+2)*(m+1-s)
    assert N(0)==2*m+2
    assert N(H)==(m+3)**2//4
    for s in range(1,H+1):
        assert N(s)-N(s-1)==m-2*s>0
        g=s+2; l=m+1-s
        assert g<=l and g+l-3==m and g-1+2*(l-1)==2*m+1-s
        stats['breakpoint']+=1
        for delta in range(1,min(s,m-2*s)):
            b=m-s-1
            assert 2*delta<l and delta<b and l-delta>s+1
            if delta==1:
                assert g-1+(l-2)+(l-1)==2*m-s
                stats['adjacent']+=1
            stats['strict interior']+=1
        if s<m-2*s:
            b=m-s-2; L=m-s
            assert b>=1 and g*L+2==N(s)-s
            assert g+2*(L-1)==2*m-s
            assert g+L<=2*m-s
            stats['boundary']+=1
    for h in range(1,m-1):
        assert N(h)==N(min(h,m-1-h))
        assert N(h)-N(0)==h*(m-1-h)
        assert 1<=min(h,m-1-h)<=H
        stats['reflections']+=1
print(stats)
