"""Exhaust the two small permutation groups used in Paper VIII, Corollary 8."""
from itertools import permutations

def census(n):
    group=list(permutations(range(n)))
    index={x:i for i,x in enumerate(group)}
    mul=[[index[tuple(a[i] for i in b)] for b in group] for a in group]
    trivial=frozenset({0})
    assert group[0]==tuple(range(n))
    def generate(gens):
        seen=set(trivial)
        stack=[0]
        while stack:
            u=stack.pop()
            for i in gens:
                v=mul[u][i]
                if v not in seen:
                    stack.append(v)
                    seen.add(v)
        return frozenset(seen)
    generators={trivial:()}
    todo=[trivial]
    while todo:
        H=todo.pop()
        for i in range(len(group)):
            if i in H:
                continue
            gens=generators[H]+(i,)
            B=generate(gens)
            if B not in generators:
                generators[B]=gens
                todo.append(B)
    transitive=[B for B in generators if len({group[b][0] for b in B})==n]
    tested=0
    for B in transitive:
        for J in generators:
            if len(J)*n!=len(B) or not J<=B:
                continue
            tested+=1
            assert any(all(group[j][i]==i for j in J) for i in range(n))
    assert len(generators)=={3:6,5:156}[n]
    print(n,len(generators),len(transitive),tested)

print("degree subgroups transitive pairs")
for n in (3,5):
    census(n)

