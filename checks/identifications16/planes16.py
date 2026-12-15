"""Cross-check the dimension-two algorithm in The same group at every place."""
from functools import cache
from itertools import combinations, product
from random import Random


def rref(rows,p):
    a = [list(row) for row in rows]
    if not a:
        return a, []
    k = 0
    pivots = []
    for j in range(len(a[0])):
        idx = next((r for r in range(k,len(a)) if a[r][j]), None)
        if idx is None:
            continue
        a[k],a[idx] = a[idx],a[k]
        inv = pow(a[k][j],-1,p)
        a[k] = [t * inv % p for t in a[k]]
        for i,row in enumerate(a):
            if i != k and row[j]:
                a[i] = [(x - row[j]*y) % p for x,y in zip(row,a[k])]
        pivots.append(j)
        k += 1
        if k == len(a):
            break
    return a[:k],pivots


def kernel(rows,n,p):
    reduced, pivots = rref(rows,p)
    out = []
    for j in range(n):
        if j not in pivots:
            v = [0]*n
            v[j] = 1
            for row,i in zip(reduced,pivots):
                v[i] = -row[j] % p
            out.append(tuple(v))
    return out


def apply(a,v,p):
    return tuple(sum(x*y for x,y in zip(row,v)) % p for row in a)


def common_lines(actions,p):
    n = len(actions[0])
    eye = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    spaces = [eye]
    for a in actions:
        new = []
        for b in spaces:
            images = [apply(a,v,p) for v in b]
            for t in range(p):
                rows = [[(y[i]-t*x[i]) % p for y,x in zip(images,b)] for i in range(n)]
                ker = kernel(rows,len(b),p)
                if ker:
                    new.append([apply(tuple(zip(*b)),v,p) for v in ker])
        spaces = new
        assert sum(map(len,spaces)) <= n
    return sum((p**len(b)-1)//(p-1) for b in spaces), spaces


def quotient(actions,line,p):
    i = next(i for i,x in enumerate(line) if x)
    v = [x*pow(line[i],-1,p) % p for x in line]
    js = [j for j in range(len(line)) if j != i]
    return [tuple(tuple((a[k][j]-v[k]*a[i][j]) % p for j in js) for k in js) for a in actions]


def intertwiners(As,Bs,p):
    n = len(As[0])
    rows = []
    for a,b in zip(As,Bs):
        for i in range(n):
            for j in range(2):
                eq = [0]*(n*2)
                for k in range(n):
                    eq[2*k+j] = a[i][k]
                for k in range(2):
                    eq[2*i+k] = (eq[2*i+k]-b[k][j]) % p
                rows.append(eq)
    return len(rref(rows,p)[1]) < 2*n


def matmul(a,b,p):
    return tuple(zip(*(apply(a,v,p) for v in zip(*b))))


@cache
def matrices(p):
    return [((a,b),(c,d)) for a,b,c,d in product(range(p),repeat=4)]


@cache
def conjugations(p):
    perms = []
    for t in matrices(p):
        ((a,b),(c,d)) = t
        det = (a*d-b*c) % p
        if det:
            z = pow(det,-1,p)
            inv = ((z*d % p,-z*b % p),(-z*c % p,z*a % p))
            perms.append({x:matmul(t,matmul(x,inv,p),p) for x in matrices(p)})
    return perms


def canonical(bs,p):
    return min(tuple(c[x] for x in bs) for c in conjugations(p))


@cache
def simple_seeds(p,k):
    # Compute the representative types once at each small seed size.
    def flags(x):
        ((a,b),(c,d)) = x
        return {t for t in range(p) if (c+d*t-t*(a+b*t)) % p == 0} | ({p} if not b else set())
    fixed = {x:flags(x) for x in matrices(p)}
    seen = set()
    for bs in product(matrices(p), repeat=k):
        if not set.intersection(*(fixed[x] for x in bs)):
            seen.add(canonical(bs,p))
    return sorted(seen)


def simple_plane(actions,p):
    n = len(actions[0])
    indices = range(len(actions))
    for k in range(1,min(3,len(actions))+1):
        for chosen in combinations(indices,k):
            known = [actions[i] for i in chosen]
            states = [bs for bs in simple_seeds(p,k) if intertwiners(known,bs,p)]
            assert 2*len(states) <= n
            for j in indices:
                if j in chosen or not states:
                    continue
                known.append(actions[j])
                states = {canonical(bs+(x,),p) for bs in states for x in matrices(p)
                          if intertwiners(known,bs+(x,),p)}
                assert 2*len(states) <= n
            if states:
                return True
    return False


def decide(actions,p):
    n = len(actions[0])
    if n < 2:
        return False
    count,spaces = common_lines(actions,p)
    if count > 1:
        return True
    if count and common_lines(quotient(actions,spaces[0][0],p),p)[0]:
        return True
    return simple_plane(actions,p)


@cache
def planes(n,p):
    result = []
    for i,j in combinations(range(n),2):
        slots = [(0,l) for l in range(i+1,n) if l != j] + [(1,l) for l in range(j+1,n)]
        for values in product(range(p),repeat=len(slots)):
            b = [[0]*n for _ in range(2)]
            b[0][i], b[1][j] = 1, 1
            for (r,l),x in zip(slots,values):
                b[r][l] = x
            result.append((i,j,b))
    assert len(result) == (p**n-1)*(p**n-p)//((p**2-1)*(p**2-p))
    return result


def brute_count(actions,p):
    def stable(i,j,b):
        for a in actions:
            for u in b:
                v = apply(a,u,p)
                if any((x-s*v[i]-t*v[j]) % p for x,s,t in zip(v,b[0],b[1])):
                    return False
        return True
    return sum(stable(i,j,b) for i,j,b in planes(len(actions[0]),p))


def compare(actions,p):
    result = decide(actions,p)
    count = brute_count(actions,p)
    assert result == bool(count), (actions,p,count)
    return count


def blockdiag(*blocks):
    n = sum(map(len,blocks))
    a = [[0]*n for _ in range(n)]
    offset = 0
    for block in blocks:
        for i,row in enumerate(block):
            a[offset+i][offset:offset+len(block)] = row
        offset += len(block)
    return tuple(map(tuple,a))


def test_special(p):
    # Multiplication by an element of F_{p^2} not in F_p.
    a = ((0,1),(1,1)) if p == 2 else ((0,2),(1,0))
    i = ((1,0),(0,1))
    assert not common_lines([a],p)[0]
    assert compare([a],p) == 1
    # Reducible over F_p, with two copies of the same nonsplit simple.
    assert compare([blockdiag(a,a)],p) == p*p+1
    # A simple plane plus a single invariant line. Quotient has no line.
    mix = [blockdiag(a,((1,),))]
    assert common_lines(mix,p)[0] == 1 and compare(mix,p) == 1
    # Add shear generators to prevent an invariant complement to that line.
    t = ((1,0,0),(0,1,0),(1,0,1))
    assert not compare(mix+[t],p)
    # One line, then a line in the quotient of a length-three Jordan block.
    assert compare([((1,1,0),(0,1,1),(0,0,1))],p) == 1
    # Same simple type under the first operator, split by the second.
    assert compare([blockdiag(a,a),blockdiag(i,a)],p) == 2
    print("nonsplit, simple, mixed and nonsplit extension examples over F_" + str(p), "passed")


def count_shears(p):
    # All hyperplanes in the 3-dimensional symmetric 2-by-2 matrix space.
    count = 0
    for f in product(range(p),repeat=3):
        if not any(f) or next(x for x in f if x) != 1:
            continue
        basis = kernel([f],3,p)
        actions = []
        for i in (0,1):
            mat = [[int(r == c) for c in range(4)] for r in range(4)]
            for j,col in enumerate(basis):
                mat[2][j],mat[3][j] = col[i],col[i+1]
            actions.append(tuple(map(tuple,mat)))
        b = sum((f[0]*x*x+f[1]*x*y+f[2]*y*y) % p == 0
                for x,y in [(0,1)]+[(1,t) for t in range(p)])
        assert brute_count(actions,p) == 1+p*b
        count += 1
    print("plane-count formula on",count,"symmetric hyperplanes over F_" + str(p), "passed")


if __name__ == "__main__":
    rng = Random(1606)
    for actions in product(matrices(2),repeat=2):
        compare(actions,2)
    print("all 256 ordered pairs of 2-by-2 matrices over F_2 passed")
    for p in (2,3):
        test_special(p)
        count_shears(p)
        for _ in range(28):
            n = rng.randrange(3,6 if p == 2 else 5)
            k = rng.randrange(1,5 if p == 2 else 3)
            actions = [tuple(tuple(rng.randrange(p) for _ in range(n)) for _ in range(n))
                       for _ in range(k)]
            compare(actions,p)
        print("28 random tuples over F_" + str(p), "passed")
