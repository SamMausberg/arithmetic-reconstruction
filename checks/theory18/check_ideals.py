"""Independent exact finite checks over F_p with E=u^e+p, all by integer arithmetic.

Represent z mod u^s, or x mod u^s for z=E*x, with s=ne+b.
Intersect kernels of the linear tests for the first m=n(s-c)
iterates. Compute colengths as image lengths by modular row reduction.
No floating point or dependencies.
"""
from itertools import product
from math import ceil


def length(rows, col_count, p, n):
    """Base-p logarithm of the image size over Z/(p^n)."""
    mod = p**n
    rows = [list(row) for row in rows if any(row)]
    total = 0
    for _ in range(col_count):
        if not rows:
            break
        unit = 1
        while not any(v % (unit*p) for row in rows for v in row):
            unit *= p
        i,j = next((i,j) for i, row in enumerate(rows)
                   for j, val in enumerate(row) if val % (unit*p))
        pivot = rows.pop(i)
        inv = pow(pivot[j]//unit, -1, mod)
        pivot = [(v*inv)%mod for v in pivot]
        assert pivot[j] == unit
        new = []
        for row in rows:
            mul = row[j]//unit
            reduced = [(a-mul*b)%mod for a,b in zip(row,pivot)]
            if any(reduced):
                new.append(reduced)
        rows = new
        v = mod//unit
        while v>1:
            total += 1
            v //= p
    return total


def systems(p, e, n, b, c, direct):
    """If direct, begin with z/E. Otherwise, begin with x and compute K_m."""
    s = n*e+b
    mod = p**n
    m = n*(s-c)
    x = {j: [int(i==j) for i in range(s)] for j in range(s)}
    for r in range(-int(direct), m+1):
        if r >= 0:
            for j,row in x.items():
                if j < (s if r==m else c) and any(row):
                    yield row
        y = {}
        for j,row in x.items():
            if j<0:
                continue
            for k in range(1,n+1):
                d = (p if r >= 0 else 1)*j - k*e
                if d < s:
                    other = y.get(d, [0]*s)
                    y[d] = [(u+(-p)**(k-1)*v)%mod for u,v in zip(other,row)]
        x = {d:row for d,row in y.items() if any(row)}


def check(p,e,n,b):
    s = n*e+b
    mono = n*b+e*n*(n+1)//2
    binom = n*e + sum(max(b,ceil((j*e+b)/p)) for j in range(1,n+1))
    ans = [n*s,mono,binom]
    for c in (b,0):
        direct = list(systems(p,e,n,b,c,True))
        via_k = list(systems(p,e,n,b,c,False))
        result = length(direct,s,p,n)
        assert result == n*e + length(via_k,s,p,n)
        ans.append(result)
        def contained(terms):
            return all(sum(row[j]*v for j,v in terms.items() if j<s)%p**n == 0
                       for row in direct)
        for i in range(n):
            j = (n-i)*e+b
            assert contained({j:p**i})
            if b == e//(p-1)+1:
                assert not contained({j-1:p**i})
            m = max(b,ceil(j/p))
            assert contained({m+e:p**i,m:p**(i+1)})
        if (p,e,n,b)==(2,2,3,3):
            assert contained({6:1,5:2,4:2,3:4})
            assert contained({5:2,4:4,3:4}) == (c==0)
    assert ans == sorted(ans, reverse=True)
    return ans


if __name__ == '__main__':
    count = 0
    print("p e n b   lengths for u^s, I_b, J_b, C_b, C_0")
    for p,e,n,t in product((2,3,5), range(1,5), range(1,5), range(2)):
        b = e//(p-1)+1+t
        ans = check(p,e,n,b)
        count += 1
        if t==0:
            print(p,e,n,b,' ',*ans)
    print('verified',count,'parameter choices')
