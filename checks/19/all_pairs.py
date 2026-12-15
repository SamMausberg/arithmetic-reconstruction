"""Appendix H. Compute multiplication modulo pi^2 at p=3 via actual Fourier matrices.

Here pi=zeta_3-1 and R/(pi^2)=F_3[pi]/(pi^2). We use sparse F_3 matrices
acting on two copies of the monomial indices, first 1 then pi. This includes
lifts of every operator rather than assuming a model for the special action.
"""
from itertools import product


def add(row, j, v):
    r = (row.get(j, 0) + v) % 3
    if r:
        row[j] = r
    else:
        row.pop(j, None)


def compose(f, g):
    result = []
    for column in g:
        c = {}
        for b, x in column.items():
            for a, y in f[b].items():
                add(c, a, x*y)
        result.append(c)
    return result


def insert(pivots, f, n):
    row = {a*n+b: x for b, col in enumerate(f[:n]) for a, x in col.items() if a < n}
    while row:
        i = min(row)
        x = row[i]
        if i not in pivots:
            pivots[i] = {j: x*y % 3 for j, y in row.items()}
            return True
        for j, y in pivots[i].items():
            add(row, j, -x*y)
    return False


def check(d, common):
    basis = list(product(range(3), repeat=d))
    address = {v: j for j, v in enumerate(basis)}
    n = len(basis)

    def matrix(rule):
        result = []
        for depth in range(2):
            for v in basis:
                column = {}
                for u, x, y in rule(v):
                    add(column, address[u]+n*depth, x)
                    if not depth:
                        add(column, address[u]+n, y)
                result.append(column)
        return result

    def scale(v):
        return (sum(v)+1)//2

    def multiplier(a):
        def action(v):
            u = tuple(k+l-2 if k+l >= 3 else k+l for k, l in zip(a, v))
            cost = scale(a)+scale(v)-scale(u)
            assert cost >= 0
            yield u, int(cost == 0), int(cost == 1)
        return matrix(action)

    # On functions on {0,1,-1}, Fourier uses kernel zeta^(xy)/pi.
    # Write zeta^(xy)=1+(zeta-zeta^2)xy/2-3(xy)^2/2.
    # Sum against 1,y,y^2 and apply the basis factors pi^ceil(degree/2).
    # Since 3=-pi^2/(1+pi), the columns below are exact to precision two.
    fourier = (
        ((0, 0, -1), (2, 1, -1)),
        ((1, -1, -1),),
        ((0, 2, 0), (2, 0, 1)),
    )

    def transform(i):
        def action(v):
            for j, x, y in fourier[v[i]]:
                yield v[:i]+(j,)+v[i+1:], x, y
        op = matrix(action)
        # F^2=(3/pi^2) reflection.
        assert compose(op, op) == matrix(lambda v: [(v, -(-1)**v[i], (-1)**v[i])])
        return op

    first = [multiplier(a) for a in basis]
    second = first
    for i in range(common, d):
        op = transform(i)
        inverse = compose(op, matrix(lambda v: [(v, -(-1)**v[i], -(-1)**v[i])]))
        assert compose(op, inverse) == first[0]
        second = [compose(op, compose(f, inverse)) for f in second]

    pi = matrix(lambda v: [(v, 0, 1)])
    span, lifted, both = {}, {}, {}
    for f in first+second:
        insert(both, f, n)
    todo = []
    for f in first:
        for g in second:
            fg = compose(f, g)
            insert(lifted, fg, 2*n)
            insert(lifted, compose(pi, fg), 2*n)
            if insert(span, fg, n):
                todo.append(fg)
    r0 = len(span)
    r1 = len(lifted)-2*r0
    generators = [f for system in (first, second)
                  for a, f in zip(basis, system) if 1 <= sum(a) <= 2]
    while todo:
        f = todo.pop()
        for g in generators:
            gf = compose(g, f)
            if insert(span, gf, n):
                todo.append(gf)
    m = 3**(d-common)
    assert r0+r1 == n*m and r1 == m*((m-1)//2)
    assert len(span) == n*m-(m*m-1)//4
    assert 2*n-len(both) == n//m
    print(d, common, n//m, r0, r1, len(span))


if __name__ == "__main__":
    print("d common intersection units exponent-one generated")
    for d in range(1, 4):
        for common in range(d+1):
            check(d, common)
