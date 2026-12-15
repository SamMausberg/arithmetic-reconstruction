"""Check every changed incidence in the vertex-deletion proof of M 10.1."""
from itertools import permutations
from functools import reduce
from operator import xor


def product(a,b):
    return (b if a&1 else 0)^((0,2,3,1)[b] if a&2 else 0)


def det(rows):
    return reduce(xor,(product(rows[0][i],product(rows[1][j],rows[2][k]))
                        for i,j,k in permutations(range(3))))


def table(data):
    # Six parameters are indexed by the lines of the flag table, skipping 5.
    v2,v3,u1,v1,u3,u2=data
    columns=[(1,0,0),(0,1,0),(0,0,1),(1,1^u1,v1),
             (1,v2,1^u2),(v3,1,1^u3),(1,1,1)]
    endpoints=[(1,3),(2,3),(3,4),(1,2),(5,6),(1,6),(2,5)]
    return {(i,j):bool(det([columns[a-1],columns[b-1],x]))
            for j,(a,b) in enumerate(endpoints,1) for i,x in enumerate(columns,1)}


base=table([0]*6)
for i in range(1,8):
    change=[0]*6
    if i not in (4,5):
        change[i-1-int(i>5)]=2
    new=table(change)
    changed=[key for key,v in base.items() if i not in key and new[key]!=v]
    assert changed == ([] if i in (4,5) else [(4,5)])
    print('deleted',i,'changed incidence',changed)
