"""Exact arithmetic in Z[zeta_p], representing powers in a redundant basis.
The only integral relation between 1, zeta, ..., zeta^(p-1) is their sum.
"""
from itertools import product

def check(p):
    def divide_pi(f):
        # Subtract a multiple of the cyclotomic polynomial, then divide by X-1.
        m, rem = divmod(sum(f), p)
        assert not rem
        out = []
        v = 0
        for c in f:
            v += m-c
            out.append(v)
        assert v == 0
        assert all(out[i-1]-out[i]==f[i]-m for i in range(p))
        return out
    def multiply_pi(f):
        return [f[i-1]-f[i] for i in range(p)]
    def multiply_power(f,n):
        for _ in range(n):
            f = multiply_pi(f)
        for _ in range(-n):
            f = divide_pi(f)
        return f
    def reduce_L(y):
        # Output in w, pi e_1, ..., pi e_(p-1) modulo pi L.
        return (sum(y[0])%p,)+tuple(sum(divide_pi([a-b for a,b in zip(row,y[0])]))%p for row in y[1:])
    def tensor(a, triple):
        y = [[0]*p for _ in range(p)]
        for r,s,t in product(*(range(p) if j is None else [j] for j in triple)):
            if a is None:
                if r == s == t:
                    y[r][0] += 1
            else:
                y[(r+s-t)%p][(a*(r-t)*(s-t))%p] += 1
        power = sum(i is not None for i in triple) - 2*int(a is not None)
        return reduce_L([multiply_power(row,power) for row in y])
    def projective(x):
        first = next(t for t in x if t)
        return tuple(t*pow(first,-1,p)%p for t in x)
    reductions = set()
    for a in [None]+list(range(p)):
        row = []
        for tr in product([None]+list(range(p)),repeat=3):
            v = tensor(a,tr)
            if tr == (None,1,0):
                expected = (0,)*p if a is None else (1,)+tuple((a*i)%p for i in range(1,p))
                assert v == expected
            row.extend(v)
        reductions.add(projective(row))
    assert len(reductions)==p+1
    print('p =',p,' generator triples per tensor =',(p+1)**3,' distinct reductions =',len(reductions))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for p in (3,5,7):
        check(p)
