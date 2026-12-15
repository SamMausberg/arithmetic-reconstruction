"""Independent finite checks for the enhanced block character theorem and finite field obstruction."""
from itertools import product, permutations, combinations
from random import Random


def field(size):
    if size == 4:
        # GF(2)[z]/(z^2+z+1), represented as binary coefficients
        def mul(a, b):
            c = (a if b & 1 else 0) ^ (2*a if b & 2 else 0)
            return c ^ (7 if c & 4 else 0)
        return range(size), int.__xor__, mul
    return range(size), lambda a,b: (a+b)%size, lambda a,b: (a*b)%size


def lincomb(weights, rows, plus, mul, n):
    answer = [0]*n
    for c, row in zip(weights, rows):
        answer = [plus(a,mul(c,b)) for a,b in zip(answer,row)]
    return tuple(answer)


def subspaces(q,n):
    field_el, plus, mul = field(q)
    for rank in range(n+1):
        for pivots in combinations(range(n),rank):
            positions = [(i,j) for i,p in enumerate(pivots) for j in range(p+1,n) if j not in pivots]
            for entries in product(field_el,repeat=len(positions)):
                rows = [[int(j==p) for j in range(n)] for p in pivots]
                for (i,j), a in zip(positions,entries):
                    rows[i][j] = a
                yield rank, [lincomb(coeff,rows,plus,mul,n) for coeff in product(field_el,repeat=rank)]


def phase(q,shape):
    values,plus,mul = field(q)
    n = sum(shape)
    N = len(shape)
    labels = [j for j,dim in enumerate(shape) for _ in range(dim)]
    if q == 3:
        characters = [[1 if (x&y).bit_count()%2==0 else 2 for y in labels] for x in range(N)]
    else:
        characters = [[(1,2,3)[(x*y)%3] for y in labels] for x in range(N)]
    vector_id = {v: i for i,v in enumerate(product(values,repeat=n))}
    dimensions = {q**r:r for r in range(n+1)}
    masks = {}
    # Compute every possible intersection's projection ranks just once.
    for r,U in subspaces(q,n):
        masks[sum(1<<vector_id[v] for v in U)] = (
            r,tuple(dimensions[len({tuple(v[i] for i in range(n) if labels[i]==j) for v in U})] for j in range(N)),
            tuple(sum(1<<vector_id[tuple(mul(c,a) for c,a in zip(char,v))] for v in U) for char in characters))
    perms = list(permutations(range(N)))
    area_equality = diag_equality = count = 0
    for r,_,shifts in masks.values():
        if r==0:
            continue
        for V,(s,_,_) in masks.items():
            if s==0:
                continue
            arr = [masks[T&V][1] for T in shifts]
            area = sum(map(sum,arr))
            D = max(sum(row[j] for row,j in zip(arr,perm)) for perm in perms)
            assert area <= N*r*s and D**2<=N*r*s, (q,shape,r,s,D,arr)
            area_equality += area==N*r*s
            diag_equality += D**2==N*r*s
            count += 1
    print(f'GF({q}) shape {shape} all {count:,} nonzero subspace pairs, all {len(perms)} matchings. Equality pairs for area {area_equality:,}, matching {diag_equality:,}',flush=True)


def finite_obstruction(q,m):
    # Rows of a_x over K=GF(q^m) are m independent scalar conditions on y.
    # Check the dimension count on all coordinates of the first failing n.
    vals,plus,mul = field(q)
    X = [v for v in product(vals,repeat=m+1) if any(v) and next(x for x in v if x)==1]
    basis_count = m+1
    others = [x for x in X if sum(a!=0 for a in x)>1]
    cols = m*len(others)+1
    n = cols + m+1
    def nonzero_kernel(matrix,n):
        rows = [list(row) for row in matrix]
        pivots = []
        for j in range(n):
            p = next((i for i in range(len(pivots),len(rows)) if rows[i][j]!=0),None)
            if p is None:continue
            i = len(pivots)
            rows[i],rows[p] = rows[p],rows[i]
            inv = next(c for c in vals if mul(c,rows[i][j])==1)
            rows[i]=[mul(inv,a) for a in rows[i]]
            for k,row in enumerate(rows):
                if i==k: continue
                neg = next(c for c in vals if plus(c,row[j])==0)
                rows[k]=[plus(a,mul(neg,b)) for a,b in zip(row,rows[i])]
            pivots.append(j)
        v = [0]*n
        j = next(j for j in range(n) if j not in pivots)
        v[j] = 1
        for i,p in enumerate(pivots):
            v[p] = next(c for c in vals if plus(c,rows[i][j])==0)
        assert all(lincomb(v, [(a,) for a in row], plus, mul,1)==(0,) for row in matrix)
        return tuple(v)
    random = Random(17)
    for _ in range(24):
        A = [[random.randrange(q) for _ in range(cols)] for _ in range(cols-1)]
        y = (0,)*basis_count+nonzero_kernel(A,cols)
        B = [[random.randrange(q) for _ in range(basis_count)] for _ in range(m)]
        x = nonzero_kernel(B,basis_count)+(0,)*cols
        assert any(x) and any(y) and not any(mul(a,b) for a,b in zip(x,y))
    print(f'GF({q}) extension degree {m}, n={n}, 24 systems of corrections annihilated.')


if __name__=='__main__':
    phase(3,(1,1,1,1))
    phase(3,(1,3))
    phase(3,(2,2))
    phase(4,(2,1,1))
    for q,m in [(2,1),(3,1),(4,1),(2,2),(3,2),(2,3)]:finite_obstruction(q,m)
