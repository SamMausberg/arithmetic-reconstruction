#!/usr/bin/env python3
"""Construct and verify the nonattaining graphs using integer orthogonal frames.
Requires only Python 3.10+.  Nonedges in the JSON are unordered pairs.
The columns of frame[v] give Q_v, and P_v=(Q_v^t Q_v)^{-1} Q_v^t.
"""
from argparse import ArgumentParser
from itertools import combinations, product
from functools import reduce
from math import gcd
from pathlib import Path
import json

def mm(a,b):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]

def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def neg(m):
    return [[-x for x in r] for r in m]

def perm(p):
    return [[int(i==x) for x in p] for i in range(len(p))]

def act(m,x):
    return [sum(a*b for a,b in zip(r,x)) for r in m]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def scaled(a,s):
    return [x*s for x in a]

def lines():
    # Q here denotes the cell of the square, not a vertex frame.
    P = [[(1 if i<2 else -1)*x for x in r] for i,r in enumerate(eye(4))]
    V = perm([2,3,0,1])
    U = [[(-1)**i*x for x in r] for i,r in enumerate(eye(4))]
    Q = perm([1,0,3,2])
    sq=[[U,V,mm(U,V)], [P,Q,mm(P,Q)],
        [mm(U,P),mm(V,Q),mm(mm(U,P),mm(V,Q))]]
    groups={}
    for iscol,t in product(range(2),range(3)):
        ctx=('C' if iscol else 'R')+str(t)
        cells=[(i,t) if iscol else (t,i) for i in range(3)]
        a,b,c=[sq[i][j] for i,j in cells]
        sign=-1 if ctx=='C2' else 1
        assert mm(a,b)==mm(b,a)==(c if sign==1 else neg(c))
        groups[ctx]=[]
        for s,tau in product([1,-1], repeat=2):
            assignment=dict(zip(cells,[s,tau,sign*s*tau]))
            h=[[int(i==j)+s*x for j,x in enumerate(r)] for i,r in enumerate(a)]
            g=[[int(i==j)+tau*x for j,x in enumerate(r)] for i,r in enumerate(b)]
            M=mm(h,g)
            y=next(row for row in M if any(row))
            d=reduce(gcd,y)
            z=[x//d for x in y]
            assert dot(z,z) in [1,2,4]
            for (i,j),epsilon in assignment.items():
                assert act(sq[i][j],z)==scaled(z,epsilon)
            groups[ctx].append((assignment,z))
    return groups

def build(n,axes=3):
    """Return (labels, forbidden pairs, integer frames of N columns)."""
    assert axes in (3,4) and n>=1
    d=2*n
    r=d*axes+1
    labels=[]; forbidden=set(); frames=[]
    def node(label,frame):
        assert len(frame)==n and all(len(x)==r for x in frame)
        labels.append(label)
        frames.append(frame)
        return len(labels)-1
    def forbid(i,j):
        assert i!=j
        forbidden.add(tuple(sorted((i,j))))
    def disjoint(S):
        for i,j in combinations(S,2):
            forbid(i,j)
    I=eye(d)
    basis=eye(r)
    anchors=[[node(f'W{i}.{b}',basis[i*d+b*n:i*d+(b+1)*n]) for b in range(2)]
             for i in range(axes)]
    disjoint(sum(anchors,[]))
    A=perm([(j+1)%d for j in range(d)])
    T=perm(list(range(0,d,2))+list(range(1,d,2)))
    C=[scaled(row,(-1)**i) for i,row in enumerate(I)]
    D=mm(A,A)
    E=mm(T,A)
    F=mm(C,A)
    assert F==neg(mm(A,C))
    assert [E[1],E[0]]+E[2:]==mm(D,T)
    ops={'1':I,'A':A,'T':T,'C':C,'D':D,'E':E,'F':F}
    tests=[('1','1','1')]
    for letter in 'ATC':
        tests.extend([(letter,'1',letter),('1',letter,letter)])
    tests.extend([('A','A','D'),('1','D','D'),('A','T','E'),('T','D','E'),
                  ('A','C','F'),('C','A','-F')])
    pairs=[(0,1),(1,2),(0,2)]
    wires={(i,j,op.lstrip('-')) for test in tests for (i,j),op in zip(pairs,test)}
    if axes==4:
        wires.add((0,3,'1'))
    assert len(wires)==16+(axes-3)
    line_data=lines()
    sign_nodes={}
    for i,j,name in sorted(wires):
        op=ops[name]
        prior=[]
        for ctx,group in line_data.items():
            current=[]
            for assignment,z in group:
                cols=[]
                for t in range(n):
                    first=scaled(I[t],z[0])
                    first[t+n]=z[1]
                    second=scaled(I[t],z[2])
                    second[t+n]=z[3]
                    col=[0]*r
                    col[i*d:(i+1)*d]=first
                    col[j*d:(j+1)*d]=act(op,second)
                    cols.append(col)
                bits=''.join('+' if b==1 else '-' for b in assignment.values())
                v=node(f'{i}{j}.{name}.{ctx}.{bits}',cols)
                for k,ids in enumerate(anchors):
                    if k not in (i,j):
                        for u in ids:
                            forbid(u,v)
                if (1,0) in assignment:
                    other=j if assignment[1,0]==1 else i
                    for u in anchors[other]:
                        forbid(u,v)
                if ctx=='R0':
                    sign_nodes.setdefault((i,j,name,assignment[0,1]),[]).append(v)
                for u,old in prior:
                    if any(old[p]!=assignment[p] for p in old.keys() & assignment.keys()):
                        forbid(u,v)
                current.append(v)
                prior.append((v,assignment))
            disjoint(current)
    for t,test in enumerate(tests):
        a,b,c=[neg(ops[s[1:]]) if s.startswith('-') else ops[s] for s in test]
        bad=(test==('T','D','E'))
        assert (mm(b,a)!=c)==bad
        if bad:
            # E and DT differ by a transposition of the two output rows.
            l,h=[row.index(1) for row in E[:2]]
            equal=[x+y for x,y in zip(I[l],I[h])]
            good=[equal]+[u for i,u in enumerate(I) if i not in (l,h)]
        else:
            good=I
        cols=[]
        for u in good:
            assert act(b,act(a,u))==act(c,u)
            cols.append(u+act(a,u)+act(c,u)+(u if axes==4 else [])+[0])
        if bad:
            cols.append(basis[-1])
        ids=[node(f'check.{t:02d}.{"/".join(test)}.{j}',cols[j*n:(j+1)*n]) for j in range(2)]
        disjoint(ids)
        reqs=[(i,j,s.lstrip('-'),1 if s.startswith('-') else -1) for (i,j),s in zip(pairs,test)]
        if axes==4:
            reqs.append((0,3,'1',-1))
        for key in reqs:
            assert len(sign_nodes[key])==2
            for v,u in product(ids,sign_nodes[key]):
                forbid(v,u)
    return labels, sorted(forbidden), frames

def verify(n,axes,save=None):
    labels,forbid,frames=build(n,axes)
    d=2*n*axes+1
    assert len(labels)==len(set(labels))=={3:416,4:442}[axes]
    norms=set()
    for cols in frames:
        for x in cols:
            norms.add(dot(x,x))
        assert all(dot(x,y)==0 for x,y in combinations(cols,2))
    for u,v in forbid:
        assert all(dot(x,y)==0 for x,y in product(frames[u],frames[v])), (labels[u],labels[v])
    assert norms <= {1,2,4,axes,2*axes}
    # The six/eight anchor frames and the exceptional last vector contain I_d.
    assert sum(frames[:2*axes],[])==eye(d)[:-1]
    assert any(eye(d)[-1] in f for f in frames)
    total=len(labels)*(len(labels)-1)//2
    print(f'G{2*axes}: {len(labels)} vertices, {total-len(forbid)} edges, '
          f'{len(forbid)} forbidden pairs, N={n}, rank={d}, squared norms {sorted(norms)}')
    if save:
        out=Path(save)
        out.mkdir(exist_ok=True,parents=True)
        g={'indexed_from':0,'vertices':labels,'nonedges':forbid}
        dest=out/f'G{2*axes}.json'
        data=json.dumps(g,separators=(',',':'))+'\n'
        if dest.exists():
            assert dest.read_text()==data, f'Graph mismatch in {dest}'
        else:
            dest.write_text(data)
    return labels,forbid,frames

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--save',type=Path,help="export or compare graph JSON in this directory")
    parser.add_argument('--sizes',type=int,nargs='+',default=[1,2,3,5])
    args=parser.parse_args()
    for axes,n in product((3,4),args.sizes):
        verify(n,axes,args.save)
