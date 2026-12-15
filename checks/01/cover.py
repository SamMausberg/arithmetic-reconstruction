"""Search for the least sum of field degrees allowing combined tests."""
from math import prod
from exhaust import period

def best_cover(d):
    needs=[r for r in range(2,d+1) if period(r)>period(r-1)
           and all(s%r for s in range(r+1,d+1) if period(s)>period(s-1))]
    full=(1<<len(needs))-1
    best=[0]+[float("inf")]*full
    for mask in range(1,full+1):
        subset=mask
        while subset:
            degree=prod(r for i,r in enumerate(needs) if subset&(1<<i))
            best[mask]=min(best[mask],best[mask^subset]+degree)
            subset=(subset-1)&mask
    assert best[full]==sum(needs)
    return needs, best[full]

if __name__=='__main__':
    print('d,required_residue_degrees,minimum_extra_dimension')
    for d in [2,3,5,9,17,33]:
        degrees,cost=best_cover(d)
        print(d,' '.join(map(str,degrees)),d*cost,sep=',')
