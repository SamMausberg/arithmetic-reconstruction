"""Check the signed fibres and graph recovery in The same group at every place."""
from itertools import combinations, product
from math import prod


def reduce_matrix(matrix,p,n):
    work = [list(row) for row in matrix]
    rows = []
    pivots = []
    for i in range(n):
        j = next((j for j,v in enumerate(work) if v[i] % p), None)
        if j is None:
            continue
        row = work.pop(j)
        a = pow(row[i],-1,p)
        row = [x*a % p for x in row]
        for v in work+rows:
            if v[i] % p:
                v[:] = [(x-v[i]*y) % p for x,y in zip(v,row)]
        pivots.append(i)
        rows.append(row)
    kernel = []
    for i in range(n):
        if i in pivots:
            continue
        v = [0]*n
        v[i] = 1
        for r,k in zip(rows,pivots):
            v[k] = -r[i] % p
        kernel.append(v)
    return kernel


def evaluation_table(a,b,edges,d):
    points = []
    for i,j in edges:
        for u in product((0,1),repeat=d-1):
            points.append(tuple(int(t==i) for t in range(a)) + tuple(int(t==j) for t in range(b)) + u)
    rows = []
    for size in range(d+1):
        for s in combinations(range(a+b+d-1),size):
            ev = tuple(prod(v[i] for i in s) for v in points)
            if any(ev):
                rows.append(ev)
    return rows,len(points)


def check_edges(a,b,edges,d,p):
    matrix,n = evaluation_table(a,b,edges,d)
    kernel = reduce_matrix(matrix,p,n)
    assert len(kernel) == len(edges)-a-b+1
    signs = [(-1)**sum(v) for v in product((0,1),repeat=d-1)]
    t = len(signs)
    for vector in kernel:
        x = vector[::t]
        assert vector == [c*s % p for c in x for s in signs]
        for i in range(a):
            assert sum(c for c,(u,v) in zip(x,edges) if u==i) % p == 0
        for j in range(b):
            assert sum(c for c,(u,v) in zip(x,edges) if v==j) % p == 0
    if p == 2 and len(kernel) <= 8:
        deps = {frozenset(i for i in range(n) if sum(kernel[r][i] for r in s) % p)
                for k in range(1,len(kernel)+1) for s in combinations(range(len(kernel)),k)}
        circuits = [s for s in deps if not any(v < s for v in deps)]
        classes = {tuple(i in s for s in circuits) for i in range(n)}
        assert len(classes) == len(edges)
        assert all(len({tuple((t*j+i) in s for s in circuits) for i in range(t)})==1
                   for j in range(len(edges)))
        for c in circuits:
            graph = [edges[i] for i in range(len(edges)) if t*i in c]
            assert all(sum(u == i for u,v in graph) in (0,2) for i in range(a))
            assert all(sum(v == j for u,v in graph) in (0,2) for j in range(b))


def expand(n,old):
    enlarged = list(old) + [(n,n+1),(n+2,n+3)]
    a, b = n+8, len(old)+5
    graph = {(x,j) for j,edge in enumerate(enlarged) for x in edge}
    graph.update((x,j) for x in range(a) for j in range(b) if x >= a-3 or j >= b-3)
    assert len(graph) == 3*n+5*len(old)+34
    return a,b,sorted(graph)


def recover(a,b,edges):
    left = [i for i in range(a) if sum(u==i for u,v in edges) != b]
    right = [j for j in range(b) if sum(v==j for u,v in edges) != a]
    assert len(left)==a-3 and len(right)==b-3
    incidence = [tuple(u for u,v in edges if v==j and u in left) for j in right]
    assert all(len(edge)==2 for edge in incidence)
    assert any(all(i not in edge for edge in incidence) for i in left)
    return incidence


if __name__ == "__main__":
    for n in (3,4):
        base = list(combinations(range(n),2))
        count = 0
        for k in range(len(base)+1):
            for old in combinations(base,k):
                args = expand(n,old)
                assert recover(*args) == list(old) + [(n,n+1),(n+2,n+3)]
                count += 1
        print(count,"labelled graphs on",n,"vertices passed the incidence enlargement check")
    examples = [(3,3,list(product(range(3),repeat=2))),
                (4,4,[(i,j) for i,j in product(range(4),repeat=2) if i != j]),
                expand(4,[(0,1),(2,3)]), expand(4,[(0,1),(1,2)])]
    for d in (1,2,3):
        for p in (2,3,5):
            for inputs in examples:
                check_edges(*inputs,d,p)
        print("d =",d,"four graphs over each of F_2, F_3, F_5 passed")
    print("All binary dependency supports checked on K_3,3 and the cube graph at orders 1,2,3.")
