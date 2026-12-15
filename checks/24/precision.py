"""Exhaustive tests for §§4 and 19 over small residue rings."""
from itertools import product, permutations
from projections import experiment


def precision(p,n,s):
    ambient = list(product(range(p**s), repeat=n))
    precisions = list(product(range(s+1), repeat=n))
    erased = [q for q in precisions if all(x in (0,s) for x in q)]
    def length(S):
        t = 0
        while p**t < len(S): t += 1
        assert p**t == len(S)
        return t
    def project(S,I):
        return {tuple(x[i] for i in I) for x in S}
    def layer(S,j):
        return {tuple(y//p**j%p for y in x) for x in S
                if all(y%p**j==0 for y in x)}
    def kernel(S,q):
        return {x for x in S if all(y%p**z==0 for y,z in zip(x,q))}
    def dual(C):
        return frozenset(x for x in ambient if all(
            sum(a*b for a,b in zip(x,y))%p**s==0 for y in C))
    catalogue = {}
    def test(C):
        V = [layer(C,j) for j in range(s)]
        D = [length(S) for S in V]
        ell = {q:length(kernel(C,q)) for q in precisions}
        bounds = {q:ell[q] for q in erased if D[0] <= q.count(s) <= D[-1]}
        E = {}
        optimal = set(permutations(range(n)))
        for q in precisions:
            B = kernel(C,q)
            assert ell[q] == min(l+sum(s-x for x,y in zip(q,t) if y==s)
                                 for t,l in bounds.items())
            E[q] = length(C)-ell[q]
            gap = 0
            for j in range(s):
                I = [i for i,x in enumerate(q) if x>j]
                rank = length(project(V[j],I))
                E[q] -= rank
                b = length(layer(B,j))
                assert D[j]-len(I) <= b <= D[j]-rank
                if b > max(0,D[j]-len(I)):
                    optimal = {o for o in optimal if
                               list(q[i] for i in o)!=sorted(q,reverse=True)}
                gap += D[j]-rank-b
                down = tuple(max(j,x) for x in q)
                for t in erased:
                    J = [i for i,y in enumerate(t) if y==s]
                    up = tuple(max(z,j+int(i in J)) for i,z in enumerate(q))
                    assert length(project(layer(B,j),J)) == ell[down]-ell[up]
            assert gap==E[q]
        assert optimal == {o for o in permutations(range(n)) if all(
            length(project(V[j],o[:D[j]]))==D[j] for j in range(s))}
        assert max(E.values()) == max(E[q] for q in bounds)
        for q in erased:
            I = [i for i,x in enumerate(q) if x==s]
            # Split iff every projected word has a lift of the same order.
            def killed(S,t):
                return {x for x in S if all(y*p**t%p**s==0 for y in x)}
            assert (E[q] == 0) == all(
                project(killed(C,t),I)==killed(project(C,I),t) for t in range(1,s))
        catalogue[C] = E
    experiment(p,n,s,test)
    for C,E in catalogue.items():
        other = catalogue[dual(C)]
        for q,v in E.items():
            assert v==other[tuple(s-x for x in q)]
    print(f'p={p}, n={n}, s={s}: {len(catalogue)} modules, '
          f'{len(catalogue)*len(precisions)} precision lists',flush=True)


if __name__ == '__main__':
    for case in ((2,2,3),(3,2,2),(2,3,2),(2,3,3)):
        precision(*case)
