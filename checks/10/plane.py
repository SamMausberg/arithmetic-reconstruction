"""All 40 tensors on the plane of order three, in two stable lattices."""
from itertools import product

def systems():
    yield 'coordinate', (0,), (0,0,0), 0
    for a,b in [(1,i) for i in range(3)]+[(0,1)]:
        D=tuple(3*(a*j%3)+b*j%3 for j in range(3))
        for c in range(3):
            yield 'line', D, (c*a,0,c*int(not a)), 1
    for q in product(range(3), repeat=3):
        yield 'plane', tuple(range(9)),q,2

def diff(r,s):
    return ((r//3-s//3)%3,(r%3-s%3)%3)
def lattice_test():
    coarse=set()
    fine=set()
    counts={}
    vals=[None]+list(range(9))
    def projective(x):
        first = next(t for t in x if t)
        return bytes((u*first)%3 for u in x)
    for tag,D,(a,b,c),power in systems():
        table={}
        for r,s,t in product(range(9),repeat=3):
            x,y=diff(r,t)
            z,k=diff(s,t)
            if (3*x+y) not in D or (3*z+k) not in D:
                continue
            i=3*((x+s//3)%3)+(y+s%3)%3
            m=(a*x*z+b*(x*k+y*z)+c*y*k)%3
            table[r,s,t]=(i,m)
        coarse.add(bytes(int((r,s,t) in table) for r,s,t in product(range(9), repeat=3)))
        out=[]
        for tr in product(vals,repeat=3):
            y=[[0]*3 for _ in range(9)]
            for rs in product(*(range(9) if j is None else [j] for j in tr)):
                if rs in table:
                    i,m=table[rs]
                    y[i][m]+=1
            # zeta^2 = -1-zeta. In basis 1,zeta the map pi is
            # (a,b) -> (-a-b,a-2b). Invert exactly when divisible.
            def div(u,v):
                assert (u+v)%3==0
                w=(u+v)//3
                return (-u+w,-w)
            def scale(A,B,C):
                u,v=A-C,B-C
                e=tr.count(None)+power-3
                for _ in range(e):
                    u,v=div(u,v)
                for _ in range(-e):
                    u,v=-u-v,u-2*v
                return u,v
            Y=[scale(*r) for r in y]
            u,v=Y[0]
            out.append((u+v)%3)
            out.extend(sum(div(x-u,z-v))%3 for x,z in Y[1:])
        fine.add(projective(out))
        counts[tag]=counts.get(tag,0)+1
    assert len(coarse)==6 and len(fine)==sum(counts.values())==40
    print('systems',counts,'standard',len(coarse),'repetition',len(fine))
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    lattice_test()
