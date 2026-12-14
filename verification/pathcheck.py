"""Independent checks of the simultaneous embedding and affine path lift.

Input sizes are deliberately small. Each tableau label is recovered before
testing, not compared via shape counts. All path heights and lengths are
rational. Admissible representatives are tested by actual affine tail counts.
"""
from functools import lru_cache
from fractions import Fraction as F
from itertools import permutations, combinations_with_replacement
from math import comb, prod
from bisect import bisect_right

def window(w,r):
    L=len(w)
    return tuple(w[i%L]+L*(i//L) for i in range(r,r+L))

def from_window(z,r):
    L=len(z)
    return tuple(z[(i-r)%L]+L*((i-r)//L) for i in range(L))

def identity_mark(r,L):
    # Index by residue modulo L, including 0.
    return tuple(r+1+(j-r-1)%L for j in range(L))

def slope(z,s):
    a=z[s];b=z[(s+1)%len(z)]
    assert (a-b+1)%len(z)==0
    return (a-b+1)//len(z)

def flip(z,s):
    a=list(z); t=(s+1)%len(z)
    a[s],a[t]=a[t]-1,a[s]+1
    return tuple(a)

@lru_cache(maxsize=16000)
def step(path,s,lower=True):
    heights=[F(0)]
    for _,q,z in path:
        heights.append(heights[-1]+q*slope(z,s))
    level=min(heights); assert level.denominator==heights[-1].denominator==1
    assert all(heights[i].denominator==1 for i in range(1,len(path))
        if heights[i-1]>heights[i] and min(heights[i:])==heights[i])
    if lower:
        if heights[-1]==level:return None
        lo=max(i for i,h in enumerate(heights)if h==level)
        hi=next(i for i in range(lo+1,len(heights))if heights[i]>=level+1)
    else:
        if level==0:return None
        hi=heights.index(level)
        lo=next(i for i in range(hi-1,-1,-1)if heights[i]>=level+1)
    ret=[]
    def put(r,q,z):
        if not q: return
        assert q>0
        if ret and (ret[-1][0],ret[-1][2])==(r,z):
            _,v,_=ret.pop()
            q+=v
        ret.append((r,q,z))
    for i,(r,q,z) in enumerate(path):
        if not(lo<=i<hi):
            put(r,q,z);continue
        b=slope(z,s); assert b>=0 if lower else b<=0
        part=q
        if lower and i+1==hi:part=(level+1-heights[i])/b
        if not lower and i==lo:part=(level+1-heights[i+1])/(-b)
        if not lower:put(r,q-part,z)
        put(r,part,flip(z,s))
        if lower:put(r,q-part,z)
    return tuple(ret)

def kr_lower(b,s):
    # Written in Kashiwara order; the actual root here is finite.
    stack=[]
    for i,row in enumerate(b):
        for _ in range(row.count(s+1)):
            if stack:stack.pop()
        stack.extend([i]*row.count(s))
    if not stack:return None
    i=stack[0];z=list(b[i]);z.remove(s);z.append(s+1)
    return b[:i]+(tuple(sorted(z)),)+b[i+1:]

def simultaneous(mu,L,h):
    # Choi (4.5) on one side; LS path closure on the other side.
    cells={():()}
    n=len(mu)
    for r in range(n,0,-1):
        a=mu[r-1];q=a-(mu[r]if r<n else 0)
        first=((r,F(q),identity_mark(r,L)),)if q else ()
        cells={((1,)*a,)+tuple(tuple(sorted(t%L+1 for t in row))for row in b): first+p
               for b,p in cells.items()}
        word=range(h[r-2]-r+2,L)if r>1 else tuple(t for j in range(L,1,-1)for t in range(1,j))
        for t in word:
            s=(t+r-1)%L
            queue=list(cells.items())
            while queue:
                b,p=queue.pop()
                c=kr_lower(b,t);v=step(p,s)
                assert (c is None)==(v is None),(mu,h,r,t,b,p,c,v)
                if c is not None:
                    assert step(v,s,False)==p
                    if c in cells:assert cells[c]==v
                    else:cells[c]=v;queue.append((c,v))
        assert len(set(cells.values()))==len(cells)
    return cells

def recording(b,L):
    rows=[[]for _ in range(L)]
    for i,row in enumerate(b,1):
        for a in row:rows[a-1].append(i)
    p=[]
    for row in reversed(rows):
        for a in row:
            for z in p:
                i=bisect_right(z,a)
                if i==len(z):z.append(a);break
                a,z[i]=z[i],a
            else:p.append([a])
    return tuple(map(tuple,p))

def kata(T,mu,h):
    n=len(mu)
    rows=list(map(list,T))+[[]for _ in range(n-len(T))]
    for i,(m,u)in enumerate(zip(mu,h),1):
        if rows[0][:m]!=[i]*m:return False
        rows=rows[1:]+[rows[0][m:]]
        for t in range(n-2,u-i-1,-1):
            top=rows[t+1];bot=[]
            for a in rows[t]:
                j=bisect_right(top,a)
                if j==len(top): top.append(a)
                else:bot.append(top[j]);top[j]=a
            rows[t:t+2]=[top,bot]
    return True

@lru_cache(maxsize=30000)
def column_ok(a,b):
    if a==b:return True
    L=len(a)
    def tail(z,j):
        return sum(max(0,1+(j-t)//L)for t in z)
    return all(tail(a,j)<=tail(b,j) for j in range(min(a),max(max(a),max(b))+1))

@lru_cache(maxsize=30000)
def lower(a,b):
    for i in range(len(a)):
        if not column_ok(tuple(sorted(window(a,i))),tuple(sorted(window(b,i)))):return False
    return True

@lru_cache(maxsize=30000)
def walk(w,h,dirs,r=1):
    L=len(w)
    if not dirs:return True
    i,d=dirs[0]
    if r<i:
        z=list(window(w,r))
        for t in range(L-2,h[r-1]-r-1,-1):
            if z[t]<z[t+1]:z[t],z[t+1]=z[t+1],z[t]
        return walk(from_window(z,r),h,dirs,r+1)
    if not column_ok(tuple(sorted(d)),tuple(sorted(window(w,r)))):return False
    # Enumerate all permitted representatives if needed; no greatest-lift assumption.
    for z in permutations(sorted(d,reverse=True)):
        q=from_window(z,r)
        if lower(q,w)and walk(q,h,dirs[1:],r):return True
    return False

def test(mu,L):
    n=len(mu)
    full=simultaneous(mu,L,tuple(range(1,n+1)))
    assert len(full)==prod(comb(a+L-1,a)for a in mu)
    labels={b:recording(b,L) for b in full}
    dirs={b:tuple((r,z)for r,_,z in path)for b,path in full.items()}
    fractional=sum(any(q.denominator!=1 for _,q,_ in p)for p in full.values())
    longest=tuple(range(L,0,-1))
    schedules=checks=0
    for h in combinations_with_replacement(range(1,n+1),n):
        if any(i>u for i,u in enumerate(h,1)):continue
        subset=simultaneous(mu,L,h)
        assert all(full.get(b)==p for b,p in subset.items())
        direct={T for T in set(labels.values())if kata(T,mu,h)}
        for b in full:
            k=labels[b]in direct; v=walk(longest,h,dirs[b])
            assert v==k==(b in subset),(b,h,labels[b],dirs[b],v,k,b in subset)
            checks+=1
        schedules+=1
    print("mu",mu,"L",L,"labels",len(set(labels.values())),"paths",len(full),
          "fractional",fractional,"schedules",schedules,"checked",checks,flush=True)
    for f in (step,column_ok,lower,walk):f.cache_clear()
    return checks

if __name__=="__main__":
    tests=[((1,1,1),5),((2,1,1),5),((2,2,1),5),((3,2,1),5),((1,1,1,1),6)]
    print("checked simultaneous KR/path/katabolism/lifting",sum(test(*e)for e in tests))
