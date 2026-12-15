"""Exact check at p=3 of the order, the two 81 by 81 Fourier matrices
and the embedded kernels. Only the Python standard library is needed.

Write pi^9=zeta-1. A polynomial in pi is a sparse integer dictionary.
Laurent powers occur before changing bases. The check below reduces them
to precision 27, greater than every reported invariant factor. It uses
3 = -pi^18/(1+pi^9) exactly, including terms needed for negative powers.
"""
from collections import Counter, defaultdict
from itertools import product

p, h, precision = 3, 9, 27
indices = list(product(range(p), repeat=4))
one = indices[0]
linear = [i for i in indices if sum(i)==1][::-1]


def digits(poly):
    """Unique balanced pi-adic digits modulo pi^27, allowing Laurent input."""
    a = defaultdict(int, poly)
    result = {}
    for i in range(min(a, default=0), precision):
        if not a.get(i):
            continue
        q, r = divmod(a[i]+1, 3)
        if r != 1:
            result[i] = r-1
        if q:
            for j in range(i+2*h, precision, h):
                a[j] -= q
                q = -q
    return result


def valuation(poly):
    return min(digits(poly), default=precision)


def subtract_multiple(target, source, shift, sign):
    ans = defaultdict(int, target)
    for i, c in source.items():
        ans[i+shift] -= sign*c
    return digits(ans)


def smith(rows):
    """DVR elimination by shifts and unit signs, using no precision-losing divisions."""
    rows = [{k: digits(v) for k, v in row.items() if digits(v)} for row in rows]
    result = []
    while True:
        rows = [row for row in rows if row]
        if not rows:
            return result
        order, r, k = min((min(v), r, k) for r, row in enumerate(rows)
                         for k, v in row.items())
        assert order >= 0
        pivot = rows.pop(r)
        result.append(order)
        for row in rows:
            while k in row:
                i = min(row[k])
                assert i >= order
                sign = row[k][i]*pivot[k][order]
                for j, value in pivot.items():
                    rem = subtract_multiple(row.get(j, {}), value, i-order, sign)
                    if rem:
                        row[j] = rem
                    else:
                        row.pop(j, None)


def label_product(i, j):
    # x_i^3=x_i on the Teichmueller labels 0, 1, -1.
    return tuple((a+b-1)%2+1 if a+b else 0 for a,b in zip(i,j))


def multiply(a, b):
    c = defaultdict(int)
    for (i, r), v in a.items():
        for (j, s), w in b.items():
            c[i+j, label_product(r,s)] += v*w
    return {k: v for k, v in c.items() if v}


def bases():
    # Terms indexed by (power of pi, label monomial).
    t = (1,2,3,7)
    z = [{(d, i): 1} for d, i in zip(t,linear)]
    z[0][2,linear[2]] = z[0][6,linear[3]] = 1
    z[1][3,linear[3]] = -1
    powers = {one: {(0,one): 1}}
    inverse = {}
    for i in indices:
        if i != one:
            r = next(j for j,v in enumerate(i) if v)
            lower = tuple(v-int(j==r) for j,v in enumerate(i))
            powers[i] = multiply(powers[lower], z[r])
        # Triangular inversion of the change from z^i to x^i.
        cost = sum(a*b for a,b in zip(t,i))
        row = defaultdict(int)
        row[-cost,i] = 1
        for (n,j), c in powers[i].items():
            if j != i:
                for (a,m), b in inverse[j].items():
                    row[n-cost+a,m] -= c*b
        inverse[i] = {k:v for k,v in row.items() if v}
    return powers, inverse


powers, inverse = bases()


def expand(a):
    """Return the z-basis coefficients of a label polynomial."""
    out = defaultdict(lambda: defaultdict(int))
    for (i,r), v in a.items():
        for (j,s), w in inverse[r].items():
            out[s][i+j] += v*w
    return out


def first_side(tensor):
    # Input keys i,j are Teichmueller monomials on both sides.
    # Output indexed by z^k on the first side only.
    rows = defaultdict(lambda: defaultdict(int))
    for (i,j), poly in tensor.items():
        for (d,k), c in inverse[i].items():
            for n,u in poly.items():
                rows[k][n+d,j] += c*u
    return rows


def order_checks():
    expected = [
        {linear[0]: {2:1}, linear[2]: {3:1,1:-1}, linear[3]: {11:1,1:-1}},
        {linear[1]: {4:1}, linear[3]: {0:1,2:-1}},
        {linear[2]: {6:1}}, {linear[3]: {14:1}}
    ]
    errors = []
    for k, lead in zip(linear,expected):
        cube = expand(multiply(powers[k], multiply(powers[k],powers[k])))
        for j, poly in lead.items():
            for i, c in poly.items():
                cube[j][i] -= c
        errors.append(min(valuation(v) for v in cube.values()))
        # Compute twice the coproduct with the exact three-label addition law.
        raw = defaultdict(lambda: defaultdict(int))
        for (n,j), c in powers[k].items():
            raw[j,one][n] += 2*c
            raw[one,j][n] += 2*c
            raw[label_product(j,j),j][n] -= 3*c
            raw[j,label_product(j,j)][n] -= 3*c
        for i, row in first_side(raw).items():
            for j, poly in expand(row).items():
                d = valuation(poly)
                assert d >= 0
                if d == 0 and i != one and j != one:
                    assert k==linear[1] and label_product(i,j)==linear[3]
                    assert sum(i)+sum(j)==3 and i[:3]==j[:3]==(0,0,0)
    assert errors[0] >= 15 and errors[1] >= 6
    print('Integral coproducts. Errors in the first two cube relations have',
          'valuation at least', *errors[:2])


def fourier(extra):
    # 2*zeta^s = 2 + (zeta-zeta^2)[s] - 3[s]^2; all terms are exact.
    # Multiply the whole matrix by the unit 2^5.
    factors = [{0:2}, {h:-1,2*h:-1}, {0:-3}]
    raw = defaultdict(lambda: defaultdict(int))
    for a,b,c,d,e in product(range(3), repeat=5):
        if e and not extra:
            continue
        i = label_product((a,b,c,d),(0,0,e,0))
        j = label_product((d,c,b,a),(0,0,e,0))
        terms = {0:1}
        for m in a,b,c,d,e:
            new = defaultdict(int)
            for k,v in terms.items():
                for shift, coefficient in factors[m].items():
                    new[k+shift] += v*coefficient
            terms = new
        for k,v in terms.items():
            raw[i,j][k] += v
    rows = first_side(raw)
    matrix = {k: expand(v) for k,v in rows.items()}
    assert len(matrix)==81
    exponents = smith(matrix.values())
    weights = (2,3,5) if extra else (2,4,4)
    expected = sorted(sum(i*d for i,d in zip(J,weights))
                      for J in product(range(3),repeat=3) for _ in range(3))
    assert exponents==expected
    # Check the four linear congruences, retaining all nonlinear contributions.
    errors = []
    for i, J in enumerate(linear):
        row = matrix[J]
        for j, shift, c in [(3-i, (1,4,4,1)[i],1), (3,0,-2) if i==3
                            else (2,3,int(extra and i==2))]:
            # The common unit is 2^4*(zeta-zeta^2)/pi^9.
            row[linear[j]][shift] += 16*c
            row[linear[j]][shift+h] += 16*c
        errors.append(min(valuation(v) for v in row.values()))
    assert min(errors)>=6
    print('A'+str(1+int(extra)), 'Smith entries', len(exponents),
          'weights', weights, 'index', sum(exponents), 'row error at least', min(errors))
    # Multiply the four exact generator pullbacks by all 81 elements of the
    # integral monomial basis, before expanding in that same basis.
    return [expand(multiply(rows[j], powers[i])) for j in linear for i in indices]


if __name__ == '__main__':
    order_checks()
    first = fourier(False)
    second = fourier(True)
    a, b, both = (smith(rows) for rows in [first,second,first+second])
    # Generic kernel is the identity. Each ideal is contained in the
    # augmentation ideal of rank 80, and 80 nonzero entries are visible.
    # Equal indices for each ideal and its sum prove integral equality.
    assert len(a)==80 and a==b==both
    print('Kernel ideals and their sum have the same 80 exponents', dict(Counter(a)))
