"""Integer-ray tests for tied carriers; no floating-point arithmetic.
All three tableaux are evaluated by pairs (slope, offset).  Dynamic choices
in a min gate are compared lexicographically; start is a sufficient bound
for the selected affine formulas. The independent pointwise checker in
interfaces.py uses individual letters rather than multiplicity gates.
"""
from itertools import combinations_with_replacement
from collections import Counter
import interfaces as point

z=(0,0)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def lo(a,b):
    global start
    if a>b:a,b=b,a
    if a[0]<b[0]:
        d=b[0]-a[0]
        start=max(start,-((b[1]-a[1])//d))
    return a

def boards(mu):
    # Semistandard multiplicity arrays, one horizontal strip per step.
    n=len(mu); a=[[0]*n for _ in range(n)]
    lengths=[0]*n
    def fill(j,r,m):
        if j==n:
            yield tuple(tuple((q,0)for q in row) for row in a);return
        if r<0:
            if not m:yield from fill(j+1,j+1,mu[j+1] if j+1<n else 0)
            return
        for c in ([m]if not r else range(1+min(m,lengths[r-1]-lengths[r]))):
            a[r][j]=c
            lengths[r]+=c
            yield from fill(j,r-1,m-c)
            lengths[r]-=c
            a[r][j]=0
    yield from fill(0,0,mu[0])

def value(A,m):
    assert all(m*s+b>=0 for row in A for s,b in row)
    return tuple(R for row in A if
        (R:=tuple(j+1 for j,(s,b)in enumerate(row)for _ in range(m*s+b))))

def toggle(A,i):
    # Bottom-up available unmatched (i+1)'s are canceled in stack order.
    n=len(A);left=[z]*n;right=[z]*n
    H=z
    for r in range(n-1,-1,-1):
        u=A[r][i]
        for q in range(r+1,n):
            d=lo(right[q],u)
            u=sub(u,d);right[q]=sub(right[q],d)
        left[r]=u;right[r]=A[r][i+1]
    for s in right:H=add(H,s)
    ans=[]
    for r in range(n-1,-1,-1):
        free=add(left[r],right[r])
        low=lo(free,H);H=sub(H,low)
        d=sub(low,left[r])
        row=list(A[r])
        row[i]=add(row[i],d);row[i+1]=sub(row[i+1],d)
        ans.append(tuple(row))
    assert H==z
    return tuple(reversed(ans))

def cycle(A,back=False):
    n=len(A)
    for i in (range(n-2,-1,-1)if back else range(n-1)):
        A=toggle(A,i)
    return A

def pair(upper,lower):
    a=b=z
    P=[];Q=[]
    for u,v in zip(upper,lower):
        t=lo(add(b,v),a)
        down=sub(t,b)
        P.append(add(u,sub(v,down)));Q.append(down)
        a=add(a,u);b=t
    return tuple(P),tuple(Q)

def glue(R,u,d):
    P=list(R)+[u]
    for k in range(len(R)-1,d-1,-1):
        P[k],P[k+1]=pair(P[k],P[k+1])
    return tuple(P)

def K(A):return glue(tuple(r[1:]for r in A[1:]),A[0][1:],0)
def D(A):return tuple(r[:-1]for r in cycle(A))
def insert(A,j):
    row=list(A[0]);row[j]=add(row[j],(0,1))
    return (tuple(row),)+A[1:]

def failure(A,h):
    v=z
    for i,r in enumerate(h):
        for t in A[1:]:v=add(v,t[i])
        u=list(A[0]);u[i]=z
        A=glue(A[1:],tuple(u),r-i-1)
    return v

def trial(mu):
    global start
    n=len(mu)
    schedules=[h for h in combinations_with_replacement(range(1,n),n-1)
               if all(i<=s for i,s in enumerate(h,1))]
    stats=Counter()
    for A in boards(mu):
        start=1
        T=value(A,1)
        point.straight(T);assert point.content(T)==mu
        R=cycle(A);assert cycle(R,True)==A
        assert value(R,1)==point.carrier(T,n)
        U=K(A);V=D(A)
        assert value(U,1)==point.K(T)
        assert value(V,1)==point.D(T,n)
        I=insert(A,0);J=cycle(insert(R,n-1),True)
        assert K(I)==U and D(J)==V
        W=D(I);Y=K(J)
        stats['boards']+=1
        stats['distinct']+=int(U!=V)
        for h in schedules:
            a,b,c,d=[failure(C,h)for C in (U,V,W,Y)]
            assert a[1]==b[1]==0 and a[0]==d[0] and b[0]==c[0]
            ok=point.run(value(U,1),mu[1:],h)
            assert ok==point.run(value(V,1),mu[1:],h)
            assert ok==(a==z)==(b==z)==(c==z)==(d==z)
            stats['pass'if ok else 'fail']+=1
        # Verify both affine formulae at two distinct scales additionally.
        for m in (start,start+1):
            t=point.scale(T,m);r=point.scale(point.carrier(T,n),m)
            it=((1,)+t[0],)+t[1:]
            jt=point.carrier((r[0]+(n,),)+r[1:],n,True)
            assert value(I,m)==it and value(J,m)==jt
            assert value(W,m)==point.D(it,n) and value(Y,m)==point.K(jt)
        stats['start_bound']=max(stats['start_bound'],start)
    print(mu,dict(stats),flush=True)
    return stats

if __name__=='__main__':
    assert __debug__
    cases=((2,2,1),(3,3,2,1),(2,2,1,1,1),(1,)*5,(1,)*6,(3,3,3,1))
    results=[trial(mu)for mu in cases]
    print('PASS:',sum(x['boards']for x in results),'points;',
          sum(x['pass']+x['fail'] for x in results),'tail tests;',
          sum(x['distinct']for x in results),'distinct pairs;',
          'maximum sufficient scale',max(x['start_bound']for x in results))
