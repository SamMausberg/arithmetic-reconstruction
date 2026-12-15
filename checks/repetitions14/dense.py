"""Compare signed slot counts with literal enumeration of selected arcs."""
from itertools import permutations, combinations
from collections import defaultdict
from random import Random

def signed(n, b, edges):
    # Vertices below b are marked. Each group contributes at most one choice.
    full=(1<<b)-1
    groups=[[(i,j)] for i,j in edges if i<b and j<b]
    for v in range(b,n):
        left=[i for i in range(b) if (i,v) in edges]
        right=[j for j in range(b) if (v,j) in edges]
        groups.append([(i,None) for i in left]+[(None,j) for j in right]+
                      [(i,j) for i in left for j in right])
    answer=0
    for C in range(1<<b):
        ways={(0,0):(-1)**C.bit_count()}
        for group in groups:
            nxt=defaultdict(int,ways)
            for i,j in group:
                I,J=(0 if a is None else 1<<a for a in (i,j))
                if bool(C&I)!=bool(C&J): continue
                for (P,Q),value in ways.items():
                    if I&P or J&Q: continue
                    if C&I:
                        flip=((P&C)>>(i+1)).bit_count()+((Q&C)>>(j+1)).bit_count()
                        if flip%2: value=-value
                    nxt[P|I,Q|J]+=value
            ways=nxt
        answer+=ways.get((full,full),0)
    return answer

def direct(n,b,edges):
    arcs=list(edges)
    count=0
    for k in range(b,min(2*b,n-1,len(arcs))+1):
        for choices in combinations(arcs,k):
            succ=dict(choices)
            heads=set(succ.values())
            if len(succ)<k or len(heads)<k: continue
            if not all(i in succ and i in heads for i in range(b)): continue
            # Any cycle meets a marked vertex.
            cycle=False
            for start in range(b):
                v=start
                while v in succ:
                    v=succ[v]
                    if v==start:
                        cycle=True
                        break
                if cycle: break
            count+=not cycle
    return count

def check():
    rng=Random(1417)
    tested=0
    for n in range(1,7):
        for b in range(1,min(n,4)+1):
            edges=[(i,j) for i,j in permutations(range(n),2) if min(i,j)<b]
            if n<=4:
                cases=(set(t) for k in range(len(edges)+1) for t in combinations(edges,k))
            else:
                cases=(set(rng.sample(edges,rng.randint(0,min(13,len(edges))))) for _ in range(160))
            for e in cases:
                assert direct(n,b,e)==signed(n,b,e),(n,b,e)
                tested+=1
    print(tested,'directed instances, with all edge sets through four vertices for one fixed marking per size')
    print('Signed slot sums exactly match acyclic selections by direct enumeration.')

if __name__=='__main__':
    check()
