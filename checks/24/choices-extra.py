"""Small exact tests of B, §43, O, J, RW and RU. Run with Python 3.10+."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


def parity(x):
    return x.bit_count() % 2


def pack(bits):
    return sum((a % 2) << i for i, a in enumerate(bits))


# B. Check all multiplicities, then the mixed product as a full multiset.
table = Counter(pack((a*c+d, a*c+b*d+e+d*e, b*c+d+b*d+e+a*e,
                      b*c+a*d+b*d+a*e+d*e, d+a*d+b*d+e+d*e))
                for a,b,c,d,e in product(range(2), repeat=5))
expected = Counter({0:5, 3:1, 12:1, 15:1})
for x in range(32):
    if x.bit_count() == 3:
        expected[x] = 2 if x < 16 else 3 - int(x-16 in (3,12))
assert expected == table
small = Counter(x for x in range(32) if not (parity(x & 7) or parity(x & 25)))
large = Counter({0:2})
large.update(x for x in range(32) if x.bit_count() == 3)
assert [sum(a.values()) for a in (table, small, large)] == [32,8,12]


def fair(rows, n):
    def low(x):
        return 1 <= x.bit_count() <= 2
    for mask in range(1<<n):
        if any(low((mask>>j)&31) for j in range(0,n,5)):
            assert sum(count*(-1)**parity(x & mask) for x,count in rows.items()) == 0


for array in (small,large,table):
    fair(array,5)
joint = Counter()
for left, right, copies in ((small,small,1),(small,large,1),(large,large,6)):
    for x,y in product(left,right):
        joint[x+32*y] += copies*left[x]*right[y]
assert sum(joint.values()) == 1024 and max(joint.values()) == 27
fair(joint,10)
triple = Counter()
for x,y,z in product(range(32),repeat=3):
    triple[x+32*y+1024*z] = (small[x]*small[y]*small[z]+small[x]*large[y]*large[z]+
                              18*large[x]*large[y]*large[z])
assert sum(triple.values()) == 32768 and max(triple.values()) == 149
# The fast Walsh transform checks every parity, including zero-valued rows.
walsh = [triple[x] for x in range(32768)]
for j in range(15):
    for x in range(32768):
        other = x^(1<<j)
        if x < other:
            walsh[x],walsh[other] = walsh[x]+walsh[other],walsh[x]-walsh[other]
for x,bias in enumerate(walsh):
    if any(1 <= ((x>>j)&31).bit_count() <= 2 for j in (0,5,10)):
        assert not bias
for n,z,min_count in ((2,28,8),(3,150,56)):
    units = 4**(n-1)
    m = ((6**(n-1)*z + units-1)//units)*units
    assert 3*min_count > 32**n//2-3*m
    assert 32**n < 6**n*z + 4*n*6**(n-1)
for n in range(1,101):
    rem, entry = 8**n, 0
    for j in range(n):
        c = (rem*pow(2**(n-j), -1, 3))%3
        assert (rem-c*2**(n-j))%3 == 0
        rem = (rem-c*2**(n-j))//3
        entry += c*2**j
    entry += rem*2**n
    assert rem >= 0 and 0 <= Fraction(16,3)**n-entry < 4*2**n
print("B. All 5-bit counts and parity tests, the 27- and 149-fold fibres, and mixed products through 100 blocks pass.")


# §43. Height three, exactly the intended conflicts and additive change of alpha.
def alpha(n, edges):
    masks = [(1<<i)|(1<<j) for i,j in edges]
    return max(x.bit_count() for x in range(1<<n) if all((x & p) != p for p in masks))


def check_paths(edges):
    targets = [3]*3
    relations = set()
    intended = set()
    for u,v in edges:
        p,x,y,z = range(len(targets),len(targets)+4)
        targets += [2,1,2,1]
        relations.update(((u,p),(x,p),(x,y),(y,z),(v,z)))
        intended.update(((u,p),(x,p),(x,y),(y,z),(v,z)))
    while True:
        closure = relations | {(i,l) for i,j in relations for k,l in relations if j == k}
        if closure == relations:
            break
        relations = closure
    actual = {(i,j) for i,j in closure if targets[i] & ~targets[j]}
    assert actual == intended
    assert alpha(len(targets),actual) == alpha(3,edges)+2*len(edges)


for mask in range(8):
    check_paths([edge for i, edge in enumerate(combinations(range(3),2)) if mask >> i & 1])
print("§43. All eight graphs on three vertices give the asserted conflict paths and independence numbers.")


# O. Generate every tournament admitting at most k inversions from a transitive one.
def inversion_numbers(n):
    pairs = list(combinations(range(n),2))
    count = 1 << len(pairs)
    inv = {pack(order[i]>order[j] for i,j in pairs):0 for order in permutations(range(n))}
    switches = {pack(x>>i & x>>j for i,j in pairs) for x in range(1<<n)}
    k = 0
    while len(inv) < count:
        new = {a^b for a,d in inv.items() if d==k for b in switches}
        k += 1
        for t in new:
            inv.setdefault(t,k)
    return inv


def delete(n, t, i):
    return pack(t>>j for j,edge in enumerate(combinations(range(n),2)) if i not in edge)


def bound(k):
    return 4*k-1+(2*k-3)**2//8


prev, counts = {0:0}, Counter()
for n in range(1,7):
    inv = inversion_numbers(n)
    for t,k in inv.items():
        if k and all(prev[delete(n,t,i)] < k for i in range(n)):
            counts[n,k] += 1
            assert n <= bound(k)
        for m in range(1,k+1):
            if all(prev[delete(n,t,i)] < m for i in range(n)):
                assert n <= bound(m)+2
    prev = inv
for k in range(1,301):
    assert max(4*k-1+a*(2*k-3-2*a) for a in range(k+1)) <= bound(k)
print("O. Critical labelled tournaments through six vertices by (n, k):",dict(counts))


# J. Use exact integer comparisons including the strict quarter-width cutoff.
for s in range(1,4097):
    assert s**4*2**(22+s) <= 2**(32*(1+s//4))
    assert s**8*2**(4*(11+s+8)) <= 2**(83*s)
assert 3**5 < 2**8
print("J. Both loss estimates pass through width 4096.")


# RW. Brute-force every subset and every rectangular cover by a single product.
def mask_of(points):
    return sum(1<<j for j in points)


rectangles = {mask_of(i+2*j for i in range(2) for j in range(3) if x>>i & 1 and y>>j & 1)
              for x in range(4) for y in range(8)}
for A in range(64):
    hull = 63
    for rect in rectangles:
        if A & ~rect == 0:
            hull &= rect
    assert hull in rectangles
    assert (hull ^ A).bit_count() == min((rect^A).bit_count() for rect in rectangles if A & ~rect == 0)
print("RW. All 64 subsets of C2 × C3 attain the least one-sided excess on their coordinate hull.")


# RU. Exact harmonic identity on all compositions of n through n=15 in powers of two.
def blocks(n):
    if n == 0:
        yield ()
    for b in (1,2,4,8):
        if b <= n:
            for rest in blocks(n-b):
                yield (b,)+rest


total = 0
for n in range(1,16):
    for parts in blocks(n):
        r = [b for b in parts for _ in range(b)]
        H = len(parts)
        assert sum(Fraction(1,b) for b in r) == H
        assert sum(r)*H-n*n == sum(Fraction((a-b)**2,a*b) for a,b in combinations(r,2))
        total += 1
print("RU. Exact reciprocal bound and reading deficit on",total,"ordered block partitions.")
