"""Small complete tests of both private-label complexity reductions.

Run with python3 complexity18.py next to scripts18.py. Standard library only.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product, combinations
from math import inf
from scripts18 import words, bits, price

X0,X1,Z,U,V = 1,2,4,8,16
N = 15
all_words = list(words(31))


def make_library(clauses, *, shortcut, independent):
    # Produce an actual list of unit rules. The rank order is computed below.
    counter = 4
    rules = []
    def new():
        nonlocal counter
        counter += 1
        return 1 << counter
    def step(a,b):
        assert a.bit_count() <= 2 and b.bit_count()==1 and not a&b
        rules.append((a,b))
    def chain(src,dst,k):
        assert k >= 1
        for _ in range(k-1):
            mids = new()
            step(src,mids)
            src = mids
        step(src,dst)
    def choice(inputs):
        target = new()
        for x in inputs:
            step(x,target)
        return target
    def joint(items, budget):
        curr = items[0]
        for nxt in items[1:]:
            tmp = new()
            step(curr | nxt,tmp)
            curr = tmp
            budget -= 1
        chain(curr,V,budget)
    token = new()
    chain(0,token,2)
    step(token,U)
    chain(Z,U,2)
    joint([Z,choice((X0,X1))], N-1)
    if shortcut:
        joint([Z,token,choice((X0,X1))], N-2)
    y0,y1 = new(),new()
    step(0,y0)
    step(0,y1)
    sign=[X0,X1,y0,y1]
    needs=[choice(sign[:2]),choice(sign[2:])]
    for clause in clauses:
        needs.append(choice(sign[i] for i in clause))
    joint(needs+[Z]+([] if independent else [token]), N-1-len(needs)-1)
    return rules


def evaluate(rules, target):
    # An independent exact solver for positive acyclic unary rules. Process
    # needed facts in reverse topological order. Have each producer ready
    # by the earliest deadline at which any of its consumers needs it.
    producers=defaultdict(list)
    for a,b in rules:
        producers[b].append(a)
    @lru_cache(maxsize=None)
    def rank(b):
        return max((1+rank(r) for a in producers[b] for r in bits(a)),default=0)
    deadlines, gifts = {},{}
    for i,(a,b) in enumerate(target):
        for x in bits(a):
            gifts[x]=i
        for x in bits(b):
            if not producers[x]:
                return inf
            deadlines[x]=i
    def solve(needed):
        if not needed:
            return 0
        x=max(needed,key=rank)
        t=needed.pop(x)
        if gifts.get(x,inf)<=t:
            return solve(needed)
        best=inf
        for a in producers[x]:
            sub=needed.copy()
            for r in bits(a):
                sub[r]=min(t,sub.get(r,inf))
            best=min(best,1+solve(sub))
        return best
    return solve(deadlines)


def satisfies(clauses,x,y):
    return all(any(i==x or i==2+y for i in clause) for clause in clauses)


def check(clauses):
    sentence = all(any(satisfies(clauses,x,y) for y in (0,1)) for x in (0,1))
    systems = [make_library(clauses,shortcut=s,independent=d)
               for s,d in [(False,False),(True,False),(True,True)]]
    tables=[{t:evaluate(R,t) for t in all_words} for R in systems]
    left,right,test=tables
    assert all(left[t]==right[t] for t in all_words if len(t)<=1)
    assert (left==right)==sentence
    catalog = [(t[0][0],t[0][1],p) for t,p in test.items() if len(t)==1 and p<inf]
    visible = {t:price(catalog,t) if not any(b&7 for _,b in t) else inf for t in all_words}
    assert (visible==test)==sentence
    for x in (0,1):
        if not any(satisfies(clauses,x,y) for y in (0,1)):
            t=(((X0,X1)[x],U),(Z,V))
            assert [tab[t] for tab in [left,right,test,visible]]==[N+3,N+2,N+2,N+3]
    for ps in product(range(3),repeat=4):
        full = 3 + min(ps[0:2]) + min(ps[2:])
        restricted = min(3 + sum(ps[2*i+1-a] if 2*i+a in cl else
                               ps[2*i+1-b] if 2*i+b in cl else min(ps[2*i:2*i+2])
                               for i in range(2) for a,b in [(0,1)])
                         for cl in clauses)
        plain = min((3+ps[x]+ps[2+y] for x,y in product(range(2),repeat=2)
                     if not satisfies(clauses,x,y)),default=inf)
        assert full<=restricted==plain
    return int(sentence)


if __name__=='__main__':
    clauses = [(i,) for i in range(4)] + list(product((0,1),(2,3)))
    cnfs = [F for k in (1,2,3) for F in combinations(clauses,k)]
    truths=sum(map(check,cnfs))
    print(f"{len(cnfs)} formulas on x,y (1 to 3 distinct nontautological clauses), "
          f"{truths} true and {len(cnfs)-truths} false quantified sentences.")
    print(f"Three private libraries and one visible catalogue per formula, "
          f"{len(all_words)} words each including empty. "
          "All static, comparison, elimination and bad-input checks passed.")
    print(f"Tree prices checked on {len(cnfs)*81} pairs of formula and sign-price vector.")
