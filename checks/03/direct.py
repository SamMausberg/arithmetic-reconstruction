"""Check the predicted implications by evaluating actual polynomials on small rings."""
from itertools import product
from math import lcm
from implications import characteristic, demands, divisors


class Ring:
    def __init__(self, a, n, mixed=False):
        self.a = a
        self.n = n
        self.p = characteristic(a)
        assert a in (2, 3, 4, 5)
        plus = (lambda x,y: x ^ y) if a == 4 else (lambda x,y: (x+y) % a)
        times = (lambda x,y: 0 if not x*y else 1 + ((x+y-2) % 3)) if a == 4 else (lambda x,y: x*y % a)
        def exp(i, j):
            if mixed:
                return None if i & j else i | j
            return i+j if i+j < n else None
        self.size = a**n
        self.all = range(self.size)
        terms = [[(i,c) for i,c in enumerate(reversed(x)) if c] for x in product(range(a),repeat=n)]
        def mult(x,y):
            z = [0]*n
            for i,c in terms[x]:
                for j,d in terms[y]:
                    k = exp(i,j)
                    if k is not None:
                        z[k] = plus(z[k],times(c,d))
            return sum(c * a**i for i,c in enumerate(z))
        def add(x,y):
            return sum(plus(x//a**i % a,y//a**i % a) * a**i for i in range(n))
        self.add = [[add(x,y) for y in self.all] for x in self.all]
        self.mul = [[mult(x,y) for y in self.all] for x in self.all]
        self.nil = [x for x in self.all if x % a == 0]
        self.sq = [x for x in self.nil if self.mul[x][x]==0]
        self.neg = [row.index(0) for row in self.add]

    def power(self,x,e):
        v = 1
        while e:
            if e & 1:
                v = self.mul[v][x]
            e >>= 1
            x = self.mul[x][x]
        return v

    def test(self,T,q):
        add, mul = self.add, self.mul
        M = all(T[mul[x][y]] == mul[T[x]][T[y]] for x in self.all for y in self.sq)
        S = all(T[add[x][y]] == add[T[x]][T[y]] for x in self.all for y in self.sq)
        C = all(T[mul[x][y]] == mul[x][T[y]] for x in range(q) for y in self.nil)
        return M,S,C

    def witness(self,q,f,j,L):
        Q = q**L
        mask = lambda b: self.power(b,Q-1)
        sub = lambda a,b: self.add[a][self.neg[b]]
        T = []
        for x in self.all:
            z = self.power(x,Q)
            if f == 0:
                selected = sub(1,mask(z))
            else:
                selected = self.mul[mask(z)][sub(1, mask(sub(self.power(z,q**f),z)))]
                for d in divisors(f):
                    if d < f:
                        selected = self.mul[selected][mask(sub(self.power(z,q**d),z))]
            T.append(self.add[x][self.mul[selected][self.power(sub(x,z),j)]])
        return T


def direct_checks():
    cases = [(2,1,j) for j in range(2,7)] + [(3,1,4),(4,1,4),(2,2,4),(5,1,3)]
    total = 0
    for q,g,n in cases + [(2,1,0)]:
        mixed = n == 0
        ring = Ring(q**g,4 if mixed else n,mixed)
        # In F2[u,v]/(u^2,v^2) all elements of the maximal ideal square to zero, and uv is nonzero.
        r,h = (2,2) if mixed else (n//2,n)
        tests = [('M',g,r),('S',g,r),('C',1,h)]
        coords = [demands(q,t) for t in tests]
        for f in range(4):
            L = lcm(g,f or 1)
            while q**L < max(h,2):
                L += lcm(g,f or 1)
            for j in range(0 if f else 2,h+2):
                T = ring.witness(q,f,j,L)
                assert ring.test(T,q) == tuple((f,j) not in c for c in coords), (q,g,n,f,j)
                total += 1
        if q==2 and g==1 and not mixed:
            basis = sorted((a,j) for a in (0,1) for j in range(0 if a else 2,n))
            data = []
            for a,j in basis:
                data.append([(ring.power(x ^ a,j) if x%2==a else 0) for x in ring.all])
            for mask in range(2**len(basis)):
                support = {b for i,b in enumerate(basis) if (mask>>i)&1}
                T = list(ring.all)
                for i,column in enumerate(data):
                    if (mask>>i)&1:
                        T = [x ^ y for x,y in zip(T,column)]
                assert ring.test(T,2) == tuple(not (c & support) for c in coords)
            print(f'F2[t]/t^{n}: tested all {2**len(basis)} normalized rules on all inputs.')
    print(f'{total} polynomial witnesses evaluated on {len(cases)+1} rings for all three laws.')


if __name__ == '__main__':
    direct_checks()
