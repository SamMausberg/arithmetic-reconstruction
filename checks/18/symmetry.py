from itertools import combinations_with_replacement,product
import sys
from pathlib import Path
from planes import mul,sub,teich,mod
z=(0,0)
pairs=list(combinations_with_replacement(range(3),2))
def code(a):
    return a[0]%3+3*(a[1]%3)
F=[(a%3,a//3)for a in range(9)]
lift=[teich(x) for x in F]
times=[[code(mul(a,b)) for b in F]for a in F]
minus=[[code(sub(a,b)) for b in F]for a in F]
recip=[0]+[times[j].index(1) for j in range(1,9)]
def sm(x,y):return minus[x][minus[0][y]]
def product9(v):
    a=1
    for x in v:a=times[a][x]
    return a
def add9(v):
    a=0
    for x in v:a=sm(a,x)
    return a
def congruence(g):
    # bar(g) M bar(g)^t
    return [[add9(times[g[i][u]][g[j][v]] for u,v in sorted({(r,s),(s,r)}))for r,s in pairs]for i,j in pairs]
def vec(M,x):
    return tuple(add9(times[a][b] for a,b in zip(row,x))for row in M)

class System:
    def __init__(self,n):
        self.n=n
        self.piv={}
    def push(self,row):
        for i in range(len(row)):
            if not row[i]:continue
            if i not in self.piv:
                u=times[recip[row[i]]]
                self.piv[i]=[u[x]for x in row]
                return True
            t=times[row[i]]
            for j in range(i,len(row)):
                row[j]=minus[row[j]][t[self.piv[i][j]]]
        return False
    def rank(self):
        return len(self.piv)-int(self.n in self.piv), len(self.piv)
def weight(e):
    w=[0,0,0]
    for k in e:
        for j in pairs[k]:w[j]+=1
    return tuple(x%4 for x in w)
def val(e,x):return product9(x[k] for k in e)

def getdata():
    vals=[list(map(int,line.split()))for line in open('coordinates.txt')]
    B=[list(zip(row[::2],row[1::2]))for row in vals]
    M=[tuple(map(code,row))for row in B]
    L={}
    for row in B:
        for s in [1,2,3,6]:
            new=[mul(lift[s],x) for x in row]
            L[tuple(map(code,new))]=new
    assert len(L)==1008
    for x,row in L.items():
        for i,j in product(range(3),repeat=2):
            w=(int(i==j),0)
            for k in range(3):
                a=x[pairs.index(tuple(sorted((i,k))))]
                w=sub(w,mul(lift[product9([a,a,a])],row[pairs.index(tuple(sorted((k,j))))]))
            assert all(y%9==0 for y in w)
    return B,M,L

def coboundary(G,B,M,L,jets):
    for b,x in zip(B,M):
        y=vec(G,x)
        by=L[y]
        before=[val(e,x)for i,e in jets]
        after=[val(e,y)for i,e in jets]
        for k,line in enumerate(G):
            a=by[k]
            for t,u in zip(line,b):a=sub(a,mul(lift[t],u))
            assert code(a)==0
            rhs=code((a[0]//3,a[1]//3))
            row=[minus[times[line[i]][before[h]]][after[h] if i==k else 0] for h,(i,e) in enumerate(jets)]
            row+=[x[j] if k==i else 0 for i in range(6)for j in range(6)]
            yield row+[rhs]

def main():
    B,M,L=getdata()
    D=System(252)
    names={}
    for d in (1,5):
        for e in combinations_with_replacement(range(6),d):
            if D.push([val(e,x) for x in M]):names[e]=weight(e)
    jets=[(i,e)for i in range(6)for e in names if len(e)==5 and names[e]==weight([i])]
    assert len(D.piv)==189 and len(jets)==75
    print("diagonal-compatible degree-five variables",len(jets))
    gs=[[[sm(int(i==j),6) for j in range(3)]for i in range(3)],
        [[int(j==(i+1)%3)for j in range(3)]for i in range(3)]]
    v=[1,4,0]
    gs.append([[sm(int(i==j),product9([6,product9([v[i]]*3),v[j]]))for j in range(3)]for i in range(3)])
    for g,expected in zip(gs,[(111,112),(86,86),(98,98)]):
        S=System(len(jets)+36)
        for eq in coboundary(congruence(g),B,M,L,jets):
            S.push(eq)
        assert S.rank()==expected
        print("ranks",*S.rank())
if __name__=='__main__':main()
