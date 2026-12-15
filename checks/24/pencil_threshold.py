"""Exact checks for the improved ranges of DP §2. Uses the supplied GF(4096) routines."""

from itertools import combinations, product
from pathlib import Path
from runpy import run_path

old = run_path(str(Path(__file__).resolve().parents[1] / '23' / 'pencil-second.py'))


def endpoints():
    count = 0
    for l in range(2, 101):
        for r in range(3 if l == 2 else 8*l-4, 14*l+1):
            # Only n below the threshold is relevant to the contradiction.
            n0 = max(r+l, ((r+2)*(l-1)**2-1+(2*l-4)) // (2*l-3))
            n1 = ((r+2)*l*l-2) // (2*l-1)
            assert n0 > l*l and (l == 2 or n0 >= l*(4*l-3))
            assert n0 <= n1
            for q in (l, (l+l*l)//2, l*l):
                for n in (n0, n1):
                    assert l*(l*l-q-r*q-l+1)+(n-l)*(2*q-l) < 0
                    count += 1
    for r in range(16, 10001):
        j = (r+4)//8
        assert 8*j-4 <= r and 16*((r+2)*j*j-1) > r*r*(2*j-1)
    print('DP arithmetic at the improved threshold', count, 'endpoints plus 9985 ranks')


def order_two():
    size, mult, divide, power, at, rank = old['field'](2)
    vectors = [(1,0), (0,1), (1,1)]
    points = [(a,b) for a,b in product(vectors, repeat=2)]
    # Tensors at the four matrix units must stay. Any one or two of the other five may go.
    optional = [i for i,(a,b) in enumerate(points) if a == (1,1) or b == (1,1)]
    count = 0
    for r in (3, 4, 5):
        for omit in combinations(optional, 5-r):
            cells = [pair for i, pair in enumerate(points) if i not in omit]
            cols = [[a[i]*b[j] for i,j in product(range(2),repeat=2)] for a,b in cells]
            assert rank(cols) == 4
            # Use each retained extra cell once in its relation to the four units.
            W = []
            for idx, c in enumerate(cols):
                if sum(c) == 1:
                    continue
                W.append([int(idx == j or (sum(d)==1 and c[d.index(1)])) for j,d in enumerate(cols)])
            assert len(W) == rank(W) == r
            assert all(not sum(w*x for w,x in zip(row,col))%2 for col in zip(*cols) for row in W)
            tangent_rows = []
            for j,(a,b) in enumerate(cells):
                for x,y in [(a,z) for z in vectors[:2]] + [(z,b) for z in vectors[:2]]:
                    tangent_rows.append([w[j]*u*v for w in W for u in x for v in y])
            assert rank(tangent_rows) == 4*r
            count += 1
    print('DP order-two grids with full differential in characteristic two',count)


def extra_rows():
    size,mul,div,powq,at,rank = old['field']()
    count = direct = maps = 0
    for l in (3,4,5,7,8,9):
        fibres = {}
        for z in range(size):
            y = powq(z,l) ^ (z if l%2 == 0 else 0)
            fibres.setdefault(y,[]).append(z)
        values = [f for f in fibres.values() if len(f)==l]
        for h in [*range(2, 2*l-4, 2), *range(2*l-4, 2*l-1)]:
            m = (h*l*l+2*l-2)//(2*l-1)
            p = h*l-m
            t,s = divmod(m,l)
            u = p-t*(l-1)
            assert len(values)>=m and (t >= l-2 or h%2 == 0)
            if u <= 0:
                direct += 1
                continue
            v = l-1-u
            assert 0 < u < s and v >= l-s
            large = [values[i*(t+1):(i+1)*(t+1)] for i in range(s)]
            small = [values[s*(t+1)+i*t:s*(t+1)+(i+1)*t] for i in range(l-s)]
            out = [[0]*(s*v) for _ in range((l-s)*u)]
            for a,b in product(range(len(large)),range(len(small))):
                A,B = large[a],small[b]
                left = [x for row in A for x in row[1:]]
                right = [x for row in B for x in row[1:]]
                coeff = {x:div(at(x,right),at(x,[z for z in left if z!=x])) for x in left}
                # Compute the variation by summing over roots, before partial fractions.
                variation = []
                for row in A:
                    functional = [0]*(l-2)
                    for x in row[1:]:
                        for k in range(l-2):
                            functional[k] ^= mul(powq(x,k),coeff[x])
                    variation.append(functional)
                expected = min(l-2,t)
                assert rank(variation)==expected
                if a < u:
                    c = B[a][0] if h%2==0 else b*u+a+1
                    assert rank(variation+[[powq(c,j) for j in range(l-2)]])==expected
                    for i,j in product(range(v),range(u)):
                        out[b*u+j][a*v+i]=powq(c,i+j)
                count += 1
            assert rank(out) == (l-s)*u
            maps += 1
    print('DP additional GF(4096) fibre calculations', count, 'variation ranks,',maps,'surjections plus', direct, 'direct cases')


if __name__ == '__main__':
    endpoints()
    order_two()
    extra_rows()
    old['check_principal']()
