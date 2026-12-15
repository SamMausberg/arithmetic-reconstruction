"""Compare §7.8 against every cyclic ordering on small lists."""
from collections import Counter
from itertools import combinations_with_replacement


def arrangements(p, entries):
    """All cyclic orders satisfying the weak inequality."""
    counts = Counter(entries)
    def visit(seq):
        if len(seq)==len(entries):
            result = []
            for d in seq:
                if result and d==p*result[-1][-1]:
                    result[-1].append(d)
                else:
                    result.append([d])
            yield tuple(sorted(map(tuple,result)))
        else:
            for d in counts:
                if counts[d] and (d<=p*seq[-1] if seq else d==entries[0]):
                    counts[d]-=1
                    yield from visit(seq+[d])
                    counts[d]+=1
    return set(visit([]))


def predictions(p,entries):
    def visit(part,left):
        if not left:
            yield tuple(sorted(part))
            return
        d = left[0]
        chain = ()
        while d in left:
            chain += (d,)
            left = list(left)
            left.remove(d)
            yield from visit(part+[chain],left)
            d *= p
    required = {(a,b) for a,b in zip(entries,entries[1:]) if b==p*a}
    def accepts(part):
        return required <= {(a,b) for t in part for a,b in zip(t,t[1:])}
    return {part for part in visit([],entries) if accepts(part)}


if __name__=='__main__':
    for p,alphabet,n in [(2,range(1,9),7),(3,range(1,10),6),(5,(1,2,3,4,5,10,15,20,25),6)]:
        total = cases = 0
        for m in range(1,n+1):
            for d in combinations_with_replacement(alphabet,m):
                if any(b>p*a for a,b in zip(d,d[1:])): continue
                A = arrangements(p,d)
                B = predictions(p,d)
                assert A == B,(p,d,A^B)
                counts = Counter(d)
                mn = m-sum(min(counts[x],counts[p*x]) for x in set(d))
                mx = m-sum(b==p*a for a,b in zip(d,d[1:]))
                assert {len(t) for t in A} == set(range(mn,mx+1))
                total += len(A)
                cases += 1
        print(f'p={p}, b<={n}: {cases} weight lists, {total} refinements')
