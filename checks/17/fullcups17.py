"""Exhaustive exact DP for Theorem 1.7 with full inputs, including uniqueness of the basis."""
from fractions import Fraction as F
from math import lcm

def best(w):
    # For each feasible cardinality store max weight, multiplicity, one basis.
    dp = [(0,1,0)]
    for i in range(len(w)//2):
        A,B = w[2*i:2*i+2]
        choices = [(0,0,0),(1,A,1),(1,B,2),(2,A+B,3)]
        nxt = [(-1,0,0)] * (i+2)
        for size,(score,count,mask) in enumerate(dp):
            for gain,extra,indices in choices:
                n = size+gain
                if n>i+1:continue
                val,ways,_ = nxt[n]
                if val<=score+extra:
                    nxt[n] = (score+extra,count+(ways if val==score+extra else 0),
                              mask | (indices<<(2*i)))
        dp = nxt
    return dp[-1]

def test(r,d):
    D = lcm(d.denominator,2)
    step = int(d*D)
    c = [0]*(2*r)
    rounds = 0
    for p in range(1,r):
        events = [[] for _ in range(2*p-1)]
        for k in range(1,p+1):
            for j in range(1,k+1):
                events[p+k-2*j].append((k,j))
        for t,evt in enumerate(events):
            x = [D,0]*r
            expected = [1,0]*r
            for k,j in evt:
                a = step*(p+1-k)
                left = step if j==k else min(D//2,a)
                idx = 2*(k-1)
                x[idx:idx+4] = [left,left,D//2,D//2]
                expected[idx:idx+4] = [0,0,1,1]
            assert all(0<=x[i]+x[i+1]<=D for i in range(0,2*r,2))
            # Put all missing arrival mass on the second cup of block p+1.
            unused = r*D-sum(x)
            assert 0 <= unused <= (1 if t%2 else 2)*(D-2*step)
            x[2*p+1] += unused
            assert min(x)>=0 and max(x)<=D and sum(x)==r*D
            assert all(sum(x[:2*j])<=j*D for j in range(1,r+1))
            w = [u+v for u,v in zip(c,x)]
            score,count,mask = best(w)
            assert w[2*p+1] <= (D//2 if t%2 else D)
            assert count==1
            assert score == sum(u*v for u,v in zip(w,expected))
            assert mask == sum(v<<i for i,v in enumerate(expected))
            c = [max(0,u-((mask>>i)&1)*D) for i,u in enumerate(w)]
            assert c[2*p:2*p+2] == [0,unused if t%2 else 0]
            rounds += 1
        assert c==[step*max(0,p-i//2) for i in range(2*r)]
    assert rounds==(r-1)**2 and max(c)==step*(r-1) and sum(c)==step*r*(r-1)
    print(f'r={r:2} d={str(d):>11} rounds={rounds:4} unique=all '
          f'max={F(max(c),D)} total={F(sum(c),D)}',flush=True)

if __name__=='__main__':
    for r in [2,3,4,5,6,7,8,9,12,16,24,32]:
        for d in [F(7,16), F(5,12), F(1,2)-F(1,10*r*r), F(1,2)-F(1,10*r)]:
            test(r,d)
