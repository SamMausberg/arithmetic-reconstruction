"""Compare all parameter collisions for the cutoff in Appendix Q."""
def orders_key(p,q,D):
    F = D//2
    h = D-2-(D-2)//(q-1)
    return F,min(p,F+1),min(q,F),h

def rows(p,q,D):
    F = D//2
    vals = {n for n in range(2,D) if (n-1)%(q-1)}
    tail = sorted(vals-set(range(2,F+1)))
    s = {i: (i if i<=F else F+1+tail.index(i)) for i in sorted(vals)}
    def row(g,n):
        return {(f,n) for f in range(g+1) if (f>0 and g%f==0) or (f==0 and n>=2)}
    result=set()
    for g in range(1,F+1):
        a,b=set(),set()
        for n in range(F//g):
            a |= row(g,n)
            b |= row(g,n+1) if (n+1)%p else set()
            result.update([frozenset(a),frozenset(b)])
    scalar=set()
    for i in sorted(vals):
        scalar.add((0,s[i]));result.add(frozenset(scalar))
    return result
def inv(R):
    J = [a for a in R if set().union(*(b for b in R if b<a))!=a]
    mins = [u for u in J if not any(v<u for v in J)]
    only = [[u for u in J if [m for m in mins if m<=u]==[x]] for x in mins]
    def chain(s):return all(x<=y or y<=x for x in s for y in s)
    nc=sorted(len(s) for s in only if not chain(s))
    if nc: F=nc[0]; h=sum(len(s) for s in only if chain(s))
    else: F=sorted(map(len,only))[1];h=sum(map(len,only))-2*F
    if F==1:return F,2,1,h
    if len(mins)==2:return F,2,2,h
    upper=[s for s in J if all(m<=s for m in mins)]
    if upper:
        a=min(sum(y<x for y in J) for x in upper)//2+1
        H=next(s for s in only if chain(s))
        k=sum(y<x for x in upper for y in H)
        def count(q):return sum(i*a-1-(i*a-1)//(q-1) for i in range(1,(F-1)//a+1) for _ in range(F//(i*a+1)))
        q=a
        while count(q)!=k:q*=a
        return F,a,min(q,F),h
    a=sum(F//i for i in range(2,F+1))-sum(sum(m<=x for m in mins)>=2 for x in J)
    return F,F+1-a,F,h
if __name__=='__main__':
 seen={};t=0
 for p in (2,3,5,7,11,13,17,19,23):
    q=p
    while q<256:
        for D in range(2,53):
            R=rows(p,q,D)
            k=orders_key(p,q,D)
            assert R==seen.setdefault(k,R),(p,q,D)
            assert k==inv(R),(p,q,D,k,inv(R))
            t+=1
        q*=p
 print(t,'field and cutoff pairs,',len(seen),'distinct orders')
