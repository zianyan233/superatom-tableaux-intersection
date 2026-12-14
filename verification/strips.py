"""Forward LLM promotion and N_H, including trailing empty positions.

This does not search for a cutoff. The finite inputs probe distinct
interfaces. The promotion generator starts with the empty tableau and
adds cells in distinct columns. It never consults D to choose a prefix.
The comparison universe is enumerated independently in row counts.
"""
from collections import Counter
from itertools import combinations
import interfaces as word
import rays

def add_strip(T,n,size):
    # Use column heights. Only a prefix of any equal-height run may
    # be raised if the result is to be a partition.
    cols=len(T[0])if T else 0
    height=[sum(j<len(R) for R in T) for j in range(cols+size)]
    for marks in combinations(range(len(height)),size):
        new=height[:]
        for j in marks:new[j]+=1
        if any(a<b for a,b in zip(new,new[1:])):continue
        U=list(T)+[()]*(n-len(T))
        for j in marks:
            r=height[j]
            assert len(U[r])==j
            U[r]+=(n,)
        t=tuple(a for a in U if a)
        word.straight(t)
        assert word.erase(t,n)==T
        yield t

def forward(mu,k,stats):
    if not mu:return {()}
    n=len(mu)
    src=forward(mu[1:],k,stats)
    out={}
    for z in src:
        for y in add_strip(z,n,mu[0]):
            stats['strips']+=1
            x=word.carrier(y,n,True)
            assert word.content(x)==mu
            assert x not in out
            out[x]=(z,y)
    for x,(z,y)in out.items():
        assert word.carrier(x,n)==y and word.D(x,n)==z
    return {x for x in out if word.ksplit(x,mu,k)}

def check(mu,stats):
    rays.start=1
    a=len(mu)
    boards=list(rays.boards(mu))if a else [()]
    points={rays.value(B,1)for B in boards}
    assert len(points)==len(boards)
    for B in boards:
        x=rays.value(B,1)
        word.straight(x)
        assert word.content(x)==mu
        assert word.carrier(x,a)==rays.value(rays.cycle(B),1)
        assert word.carrier(x,a,True)==rays.value(rays.cycle(B,True),1)
    k0=mu[0] if a else 1
    sizes=[]
    for k in range(k0,k0+a+2):
        lhs=forward(mu,k,stats)
        assert lhs<=points
        sizes.append(len(lhs))
        stats['level']+=1
        for T in points:
            expected=T in lhs
            assert expected==word.atoms(T,mu,k)
            stats['yes'if expected else 'no']+=1
            for e in (0,1,3,7):
                padded=mu+(0,)*e
                H=tuple(min(a+e,i+k-m) for i,m in enumerate(padded,1))
                assert word.run(T,padded,H)==expected,(mu,T,k,e)
                stats['padded']+=1
    print(mu,'tableaux',len(points),'atom counts at consecutive k from',k0,sizes)

if __name__=='__main__':
    assert __debug__
    stats=Counter()
    cases=((),(1,),(3,),(3,2),(2,2),(3,2,1),(2,2,2,2),(2,2,1,1,1),
           (3,3,2,1),(4,3,2,1),(4,2,2,1,1),(1,)*6,(3,1,1,1,1,1))
    for mu in cases:check(mu,stats)
    print('PASS',dict(stats))
