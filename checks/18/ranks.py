"""Direct calculation over Z[i]/9. This file needs no input data or third-party modules."""
from itertools import product,combinations_with_replacement

# Encode a+bi by a+9b with both digits in 0..8.
def c(a,b):return a%9+9*(b%9)
def neg(x):return c(-x%9,-(x//9))
def bar(x):return c(x,-(x//9))
def mod3(x):return c(x%3,x//9%3)
def unit(x):return mod3(x)!=0
def div3(x):
    assert not unit(x)
    return c((x%9)//3,x//27)
def norm(x):return ((x%9)**2+(x//9)**2)%3
R=range(81)
K=[x for x in R if mod3(x)==x]
mul=[[c(x%9*(y%9)-(x//9)*(y//9),x%9*(y//9)+(x//9)*(y%9))for y in R]for x in R]
sub=[[c(x%9-y%9,x//9-y//9)for y in R]for x in R]
inv={x:mul[x].index(1) for x in R if unit(x)}
def pr(*args):
    r=1
    for x in args:r=mul[r][x]
    return r
def sm(*args):
    r=0
    for x in args:r=sub[r][x]
    return neg(r)
def teich(x):
    a=pr(x,x,x)
    return pr(a,a,a)
def dot(x,y):return sm(*(mul[u][v] for u,v in zip(x,y)))
def reps():
    S=set()
    for a,b,c0 in product(K,repeat=3):
        if (norm(a)+norm(b)+norm(c0))%3!=1:continue
        r=list(map(bar,[a,b,c0]))
        for d,e in product(K,repeat=2):
            if (norm(b)+norm(d)+norm(e))%3!=1 or unit(dot(r,(b,d,e))):continue
            s=list(map(bar,[b,d,e]))
            for f in K:
                if (norm(c0)+norm(e)+norm(f))%3!=1:continue
                if unit(dot(r,(c0,e,f))) or unit(dot(s,(c0,e,f))):continue
                S.add((a,b,c0,d,e,f))
    assert len(S)==1008
    orbits=[]
    while S:
        x=min(S)
        O={tuple(mod3(mul[t][z])for z in x)for t in K if norm(t)==1}
        assert len(O)==4 and O<=S
        S-=O
        orbits.append(x)
    return orbits
def matrix(x):
    a,b,c0,d,e,f=x
    return [[a,b,c0],[b,d,e],[c0,e,f]]
def mm(U,V):return [[dot(u,v)for v in zip(*V)] for u in U]
def inverse_teich(x):
    T=matrix(list(map(teich,x)))
    S=[list(map(bar,r))for r in T]
    TST=mm(mm(T,S),T)
    Y=[[sub[mul[2][T[i][j]]][TST[i][j]]for j in range(3)]for i in range(3)]
    assert mm(S,Y)==[[int(i==j)for j in range(3)]for i in range(3)]
    return tuple(Y[i][j] for i,j in combinations_with_replacement(range(3),2))
def change(x):
    a,b,c0,d,e,f=x
    det=sm(pr(a,d,f),pr(2,b,c0,e),neg(pr(a,e,e)),neg(pr(d,c0,c0)),neg(pr(f,b,b)))
    t=mul[3][det]
    return (sub[a][pr(t,d,f)],b,c0,sub[d][pr(t,a,f)],e,sub[f][pr(t,a,d)])
def span(v,base):
    for i,row in base:
        if v[i]:
            m=mul[v[i]]
            v=[sub[a][m[b]] for a,b in zip(v,row)]
    for i,x in enumerate(v):
        if unit(x):
            m=mul[inv[x]]
            base.append((i,[m[y]for y in v]))
            return None
    return v
def dimensions(cols,d):
    sig=[]
    a=[]
    for l in range(d%4,d+1,4):
        for e in combinations_with_replacement(range(6),l):
            if len(a)==252:return 252,0
            v=[1]*252
            for j in e:v=[mul[x][y] for x,y in zip(v,cols[j])]
            z=span(v,a)
            if z is not None and any(z):sig.append([div3(x)for x in z])
    r=len(a)
    for z in sig:span(z,a)
    return r,len(a)-r
if __name__=="__main__":
    B=list(map(inverse_teich,reps()))
    C=list(map(change,B))
    print("degree residue_rank raw_three_pivots corrected_three_pivots")
    for d in range(11):
        r,t=dimensions(list(zip(*C)),d)
        if 4<=d<=6:
            q,w=dimensions(list(zip(*B)),d)
            assert q==r
        else:w=0
        print(d,r,w,t,flush=True)
        assert t==0

