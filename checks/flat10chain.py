"""Check the shorter obstruction with seven flags and no auxiliary vertex."""
from itertools import combinations, product
from collections import Counter
from incidences import lines, planes, exceptional
from horn import violation

permutation = (1,2,3,0,6,5,4)
forms = [planes[j] for j in permutation]
def pairing(i,j):
    return sum(a*b for a,b in zip(lines[i], forms[j]))%4
def det(a,b,c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
def zero(form,v):
    return sum(a*b for a,b in zip(form,v))%4==0

vertices = range(7)
assert Counter(0 if pairing(i,j)==0 else 1 if pairing(i,j)==2 else 2 for i,j in product(vertices, repeat=2)) == {0:20,1:1,2:28}
assert all(pairing(i,i)==0 for i in vertices)
assert pairing(3,4)==2
print('Seven flags. The sole exceptional pairing is A against D+H.')
triples = list(product(range(4),repeat=3))
cases=Counter()
def bands(i,j):
    a,b=pairing(i,j),pairing(j,i)
    assert a%2 or b%2
    if a==2:
        case='exceptional'
        E2 = lines[1]
        Y = (1,3,0)
        assert det(lines[i],E2,lines[j])%2 and det(lines[j],Y,E2)%2
        assert zero(forms[i],E2) and zero(forms[j],Y)
        assert all((x+2*y-z)%4==0 for x,y,z in zip(lines[i],E2,Y))
        u=(-1,-1,2)
        v=(-4,-2,-2,0,4,4)
    else:
        assert b!=2
        case='forward' if a==0 else 'backward' if b==0 else 'opposite'
        u={'forward':(-1,-1,2),'backward':(-2,1,1),'opposite':(-2,0,2)}[case]
        v=tuple(2*x for x in u for _ in range(2))
        assert any(det(lines[i],x,lines[j])%2 and
            (b==0 or zero(forms[i],x)) and (a==0 or zero(forms[j],x)) for x in triples)
    cases[case]+=1
    assert v.count(-4)=={0:0,1:2,2:1,3:2}[a]
    assert v.count(4)=={0:0,1:2,2:1,3:2}[b]
    w=tuple(4*x for x in u)
    assert sum(u)==sum(v)==sum(w)==0
    shift=7*(j-i)
    if case=='exceptional':
        # Existing two-factor calculation with the second shift b-2.
        digits=[shift-1]*2+[2*shift-4,2*shift-2,2*shift-2,2*shift]+[4*shift-4]*2
        sums=[0]
        for d in digits:
            sums += [s+d for s in sums]
        assert exceptional(shift-2)==sorted(sums)
    shifted=[tuple(s+q*shift for s in row) for q,row in zip((1,2,4),(u,v,w))]
    assert shifted[0][-1]<shifted[1][0] and shifted[1][-1]<shifted[2][0]
    return shifted
data={(i,j):bands(i,j) for i,j in combinations(vertices,2)}
for i,j,k in combinations(vertices,3):
    for a,b,c in zip(data[i,j],data[j,k],data[i,k]):
        assert sum(a)+sum(b)==sum(c)
        assert violation(a,b,c) is None
print('Cases',sorted(cases.items()))
print('21 segments, 35 cuts, 105 Horn tests and all 256 exceptional exponents checked.')
