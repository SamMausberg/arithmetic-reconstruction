"""Check the one-to-one reduction of ordered cliques to listed diagonal rank.

For every graph on four vertices and clique order 2, 3, 4, enumerate
the assignments of the split, subdivided constraint graph by propagation.
Use additive coordinates of F_16 to recover the other diagonal variables
from the required entries of the Schur complement. Only sums of elements
and multiplication by 0 or 1 occur here. See lists16.py for an independent
rank calculation on the full matrix over F_4.
"""
from itertools import combinations, product


def instance(r):
    paths = [[(i, j) for j in range(r) if j != i] for i in range(r)]
    vertices = [u for path in paths for u in path]
    base = [(a,b,False) for path in paths for a,b in zip(path,path[1:])]
    base += [((i,j),(j,i),True) for i,j in combinations(range(r),2)]
    edges = []
    for e,(a,b,compare) in enumerate(base):
        edges.append((a,e,False))
        edges.append((b,e,compare))
    vertices.extend(range(len(base)))
    assert all(1 <= sum(v in (a,b) for a,b,_ in edges) <= 3 for v in vertices)
    return vertices, edges, paths


def completions(r,graph):
    V,E,paths = instance(r)
    D = range(4)
    # The new vertex (right, high bits) represents the first endpoint.
    lists = [{a ^ (b << 2) for a,b in product(D,repeat=2)
              if ((b,a) in graph if different else a == b)}
             for i,j,different in E]
    domains = {u:tuple(x << 2 if isinstance(u,int) else x for x in D) for u in V}
    order = [x for p in paths for x in p]
    # Eliminate intermediate vertices as soon as their first value is known.
    order = [y for x in order for y in [x]+[v for u,v,t in E if u==x and not t
            and next(w for w,z,_ in E if z==v)==x]]
    assert set(order)==set(V) and len(order)==len(V)
    adjacent = [(i,j) for i,j in combinations(range(len(E)),2)
                if set(E[i][:2]) & set(E[j][:2])]
    inc = [{0}|{i+1 for i,e in enumerate(E) if u in e[:2]} for u in V]
    inc.extend({0,i+1} for i in range(len(E)))
    inc.extend({i+1,j+1} for i,j in adjacent)
    cols = {p:[] for p in combinations(range(len(E)+1),2)}
    for j,s in enumerate(inc):
        for p in combinations(sorted(s),2):
            cols[p].append(j)
    # The coefficient system on the auxiliary off-diagonal equations has
    # exactly one forced variable per pair. No auxiliary column couples them.
    assert sum(bool(a) for a in cols.values())==len(E)+len(adjacent)
    assert all(sum(k>=len(V) for k in a)==1 for a in cols.values() if a)
    solutions = {}
    x = {}
    def search(pos):
        if pos == len(order):
            values=[x[u] for u in V]+[None]*(len(inc)-len(V))
            for ids in cols.values():
                if not ids:
                    continue
                target, = (i for i in ids if i>=len(V))
                v=0
                for i in ids:
                    if i!=target:
                        v^=values[i]
                assert values[target] is None
                values[target]=v
            assert all(values[len(V)+j] in lst for j,lst in enumerate(lists))
            y=[0]*(1+len(E))
            for v,s in zip(values,inc,strict=True):
                for i in s: y[i]^=v
            clique=tuple(x[p[0]] for p in paths)
            assert clique not in solutions
            solutions[clique]=tuple(values+y)
            return
        u=order[pos]
        for value in domains[u]:
            x[u]=value
            if all(i not in x or j not in x or (x[i]^x[j]) in lst
                   for (i,j,_),lst in zip(E,lists,strict=True)):
                search(pos+1)
            del x[u]
    search(0)
    assert len(set(solutions.values()))==len(solutions)
    return set(solutions)


if __name__=='__main__':
    pairs=list(combinations(range(4),2))
    for r in (2,3,4):
        total=0
        for mask in range(64):
            graph={e for i,e in enumerate(pairs) if mask>>i & 1}
            want={p for p in combinations(range(4),r) if set(combinations(p,2)) <= graph}
            got=completions(r,graph)
            assert want==got
            total+=len(got)
        print(f'Order {r}: 64 graphs, {total} cliques and as many distinct completions.')

