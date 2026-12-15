"""Exhaustive finite checks for the observations section. Python 3, standard library."""
from functools import lru_cache
from itertools import product, combinations
from collections import Counter

def log2(n):
    assert n > 0 and n & (n - 1) == 0
    return n.bit_length() - 1

def dot(x, y):
    return sum(a * b for a,b in zip(x,y)) % 4

vectors = tuple(product(range(4), repeat=2))
Z = frozenset([(0,0)])

@lru_cache(None)
def scale(n,V):
    return frozenset((n*x % 4,n*y % 4) for x,y in V)

@lru_cache(None)
def join(V,W):
    return frozenset(((x+a)%4,(y+b)%4) for x,y in V for a,b in W)

def cyclic(v):
    return frozenset((i*v[0]%4,i*v[1]%4) for i in range(4))

def all_orders():
    units = sorted({cyclic(v) for v in vectors} - {Z}, key=sorted)
    assert len(units)==9
    intervals = failures = families = pairs = 0
    for flags in product((0,1),repeat=len(units)):
        selected = [v for v,f in zip(units,flags) if f]
        single = set(selected) | {scale(2,v) for v in selected}
        single.discard(Z)
        cost = {Z:0}
        good = True
        for num in range(1,len(single)+1):
            for B in combinations(single,num):
                Y = U = V = Z
                for J in B:
                    a = J if len(J)==2 else scale(2,J)
                    U = join(U,a)
                    V = join(V,scale(2,J))
                    Y = join(Y,J)
                cost.setdefault(Y,num)
                short = len(Y) // len(scale(2,Y))
                assert len(U) <= short and len(V)*len(U) <= len(Y)
                good &= len(U)==short
                families += 1
        P = sorted(cost,key=len)
        h = {}
        for Y in P:
            h[Y] = max((h[U]+1 for U in P if U<Y),default=0)
            assert h[Y] == log2(len(Y))
        violations = []
        for U,V in combinations(P,2):
            pairs += 1
            common = [T for T in P if T <= U&V]
            X = max(common,key=len)
            assert all(A<=X for A in common)
            gap = cost[join(U,V)]+cost[X]-cost[U]-cost[V]
            if gap>0:
                violations.append((gap,U,V))
        assert good == (not violations)
        if violations:
            assert any(gap==1 and (U in single or V in single) for gap,U,V in violations)
            failures+=1
        for Y in P:
            for X in P:
                if not X<Y:
                    continue
                I = [A for A in P if X<=A<Y]
                covers = [A for A in I if not any(A<B for B in I)]
                b = max((A for A in I if all(A<=B for B in covers)),key=len)
                assert b==join(X,scale(2,Y))
                d = min(cost[A] for A in P if join(X,A)==Y)
                assert d==h[Y]-h[b]
                assert all(h[Y]-h[A]==1 for A in covers)
                intervals+=1
    print('Z/4 rows in dimension two, all 512 subsets of nine cyclic modules')
    print('families',families,'strict intervals',intervals,'unordered distinct pairs',pairs,'orders violating submodularity',failures)

@lru_cache(None)
def measure(rows,q):
    # Enumerate the observed values on the sixteen possible inputs.
    return log2(len({tuple(dot(x,y)%(1<<t) for y,t in zip(rows,q)) for x in vectors}))

def matrix_excess(rows):
    corners = tuple(product(range(2),repeat=4))
    r = {c:measure(rows,c) for c in corners}
    answer = {}
    for q in product(range(3),repeat=4):
        H = measure(rows,q)
        E = H-sum(r[tuple(int(t>j) for t in q)] for j in range(2))
        assert E>=0
        answer[q] = E
    assert max(answer.values())==max(E for q,E in answer.items() if q.count(2)==2 and q.count(0)==2)
    return answer

def free_codes():
    # Each free summand admits an identity chart in some pair of coordinates.
    # In every chart direct enumeration of the dual checks the complement formula.
    total = Counter()
    for (a,b),(c,d) in product(vectors,repeat=2):
        rows = ((1,0),(0,1),(a,b),(c,d))
        dual = ((-a%4,-c%4),(-b%4,-d%4),(1,0),(0,1))
        E = matrix_excess(rows)
        F = matrix_excess(dual)
        assert all(E[q]==F[tuple(2-t for t in q)] for q in E)
        total[max(E.values())]+=1
        measure.cache_clear()
    print('Free rank two in length four, identity chart with 256 matrices, all 81 precision lists and their complements')
    print('maximum excess counts',sorted(total.items()))

def determinant(x,y,z):
    return sum(x[i]*(y[(i+1)%3]*z[(i+2)%3]-y[(i+2)%3]*z[(i+1)%3]) for i in range(3))

def fano():
    # Columns are indexed by nonempty 3-bit subsets. The first six
    # determinants have the valuations of the parameters in their given order.
    lines = [(3,4,7),(1,2,3),(5,2,7),(1,4,5),(6,1,7),(2,4,6),(3,5,6)]
    def columns(a,b,c,d,e,f):
        return [None,(1,0,0),(0,1,0),(1,1+a,b),(0,0,1),(1,d,1+c),(f,1,1+e),(1,1,1)]
    p=columns(*([4]*6))
    dets=[determinant(p[i],p[j],p[k]) for i,j,k in lines]
    assert all(abs(x)==4 for x in dets[:-1]) and dets[-1]==30
    assert all(determinant(p[i],p[j],p[k])%2 for i,j,k in combinations(range(1,8),3) if i^j^k)
    print('Integral mixed-characteristic example, seven signed minors',dets,'all other triples odd')
    # For binary residue fields the digits of pi^i are binary,
    # with each carry advancing by v(2). For F4 use the characteristic-two
    # field with relation a^2=a+1 in each digit.
    for name,s,q,e in [('Z/4',2,2,1),('F2[t]/t^2',2,2,9),('Z/8',3,2,1),
                       ('F2[t]/t^3',3,2,9),('Z[u]/(u^2-2,u^3)',3,2,2),('F4[t]/t^2',2,4,9)]:
        S=range(q**s)
        ideal=range(0,q**s,q)
        def digits(a):
            return [(a//q**i)%q for i in range(s)]
        def pack(c):
            total=0
            for i in range(s):
                total+=(c[i]%q)*q**i
                if i+e<s:
                    c[i+e]+=c[i]//2
            return total
        def add(x,y):
            if q==4:
                return x^y
            return pack([a+b for a,b in zip(digits(x),digits(y))])
        plus=[[add(x,y) for y in S] for x in S]
        neg=[plus[x].index(0) for x in S]
        def times(x,y):
            c=[0]*s
            for i,a in enumerate(digits(x)):
                for j,b in enumerate(digits(y)[:s-i]):
                    if q==2:
                        c[i+j]+=a*b
                    elif a and b:
                        c[i+j]^=1+((a+b-2)%3)
            return pack(c)
        mult=[[times(x,y) for y in S] for x in S]
        val=[next((i for i,b in enumerate(digits(x)) if b),s) for x in S]
        assert val[plus[1][1]]==min(e,s)
        def det(x,y,z):
            acc=0
            for i in range(3):
                j,k=(i+1)%3,(i+2)%3
                delta=plus[mult[y[j]][z[k]]][neg[mult[y[k]][z[j]]]]
                acc=plus[acc][mult[x[i]][delta]]
            return acc
        realized=Counter()
        predicted=Counter()
        for entry in product(ideal,repeat=6):
            p=columns(*entry)
            levels=tuple(val[det(p[i],p[j],p[k])] for i,j,k in lines)
            assert levels[:6]==tuple(val[x] for x in entry)
            realized[levels]+=1
            last=plus[1][1]
            for x in entry:
                last=plus[last][neg[x]]
            predicted[tuple(val[x] for x in entry)+(val[last],)]+=1
        assert realized==predicted
        for b in product(range(1,s+1),repeat=7):
            t=min(b)
            count=b.count(t)
            possible=(s<=e) if t==s else (t<=e and (count%2==(t==e) if q==2 else (t==e or count>1)))
            assert possible==(b in realized)
        print(name,'normalized lifts',sum(realized.values()),'valuation lists',len(realized))
        if s==2 and q==2:
            assert max(realized.values())==1
            print('  broken lines and multiplicities',sorted(Counter(b.count(1) for b in realized).items()))

if __name__=='__main__':
    all_orders()
    free_codes()
    fano()
