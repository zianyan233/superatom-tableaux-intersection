"""Negative LS probes outside the complete KR image, and the root-string
recognizer on both sides of its boundary. Uses primitives in pathcheck.py.
"""
from pathcheck import simultaneous, step, walk, identity_mark
from itertools import combinations_with_replacement

def admit(path,mu,L,h):
    p=path
    for r,q in enumerate(mu,1):
        # Product order, i.e. opposite to the saturation construction.
        if r==1:word=(i for k in range(2,L+1)for i in range(k-1,0,-1))
        else:word=((t+r-1)%L for t in range(L-1,h[r-2]-r+1,-1))
        for s in word:
            while (a:=step(p,s,False))is not None:
                assert step(a,s)==p
                p=a
        m=q-(mu[r]if r<len(mu)else 0)
        if m:
            if not p or p[0]!=(r,m,identity_mark(r,L)):return False
            p=p[1:]
    assert not p
    return True

def test(mu,L):
    n=len(mu)
    root=tuple(range(1,n+1))
    longest=tuple(range(L,0,-1))
    full=set(simultaneous(mu,L,root).values())
    outer={q for p in full for i in range(L)if(q:=step(p,i))is not None}-full
    assert outer
    assert not {q for p in full for i in range(L)if(q:=step(p,i,False))is not None}-full
    for p in outer:
        assert not walk(longest,root,tuple((r,z)for r,_,z in p))
    positive=negative=0
    for h in combinations_with_replacement(root,n):
        if any(i>u for i,u in enumerate(h,1)):continue
        image=set(simultaneous(mu,L,h).values())
        for p in full|outer:
            k=admit(p,mu,L,h)
            assert k==(p in image)
            if k:positive+=1
            else:negative+=1
    print(mu,L,"exterior",len(outer),"accepted",positive,"refused",negative,flush=True)
    walk.cache_clear();step.cache_clear()

if __name__=="__main__":
    for mu,L in [((1,1,1),5),((2,1,1),5),((2,2,1),5),((1,1,1,1),6)]:test(mu,L)
