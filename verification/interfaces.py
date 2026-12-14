"""Small witnesses separating the statements used in the tableau argument.
No imports from existing tableau or crystal code. Not a proof by enumeration.
"""
from collections import Counter, deque

def unpack(s):
    return tuple(tuple(map(int,t)) for t in s.split("/"))
def pack(T):
    return "/".join("".join(map(str,row)) or "-" for row in T) or "."
def content(T):
    bag=Counter(a for row in T for a in row)
    return tuple(bag[i] for i in range(1,max(bag,default=0)+1))
def straight(T):
    assert all(R and tuple(sorted(R))==R for R in T)
    for U,B in zip(T,T[1:]):
        assert len(U)>=len(B) and all(u<b for u,b in zip(U,B))
def rectify(T):
    out=[]
    for row in reversed(T):
        for x in row:
            for R in out:
                i=next((p for p,y in enumerate(R)if y>x),len(R))
                if i==len(R):
                    R.append(x)
                    break
                R[i],x=x,R[i]
            else:out.append([x])
    ret=tuple(tuple(R)for R in out)
    straight(ret)
    return ret
def pair(U,B):
    # Match each b in B to an earlier available strictly smaller a in U.
    free=deque(U); up=list(U); down=[]
    for b in B:
        if free and free[0]<b:
            free.popleft()
            down.append(b)
        else:up.append(b)
    return tuple(sorted(up)),tuple(down)
def strip(A,i):
    return tuple(z for z in A if z>i)
def run(T,mu,h,record=False):
    n=len(mu)
    A=list(T)+[()]*(n-len(T))
    tr=[]
    for i,(a,t) in enumerate(zip(mu,h),1):
        tr.append(pack(A))
        if A[0].count(i)!=a:
            return (False,i,tr) if record else False
        A=A[1:]+[strip(A[0],i)]
        for r in range(n-2,t-i-1,-1):
            A[r],A[r+1]=pair(A[r],A[r+1])
    return (True,0,tr) if record else True
def ksplit(T,mu,k):
    i=0
    while i<len(mu):
        m=min(len(mu)-i,k-mu[i]+1)
        if len(T)<m or any(T[j].count(i+j+1)!=mu[i+j]for j in range(m)):return False
        T=rectify(T[m:]+tuple(strip(T[j],i+m)for j in range(m)))
        i+=m
    return True
def toggle(T,i):
    # Pair by scanning from the opposite end of the reading word.
    stack=[];left=[]
    for r,R in enumerate(T):
        for c in range(len(R)-1,-1,-1):
            if R[c]==i:stack.append((r,c))
            if R[c]==i+1:
                if stack:stack.pop()
                else:left.append((r,c))
    U=list(map(list,T))
    for j,(r,c) in enumerate(left+stack): U[r][c]=i+int(j<len(stack))
    V=tuple(map(tuple,U))
    straight(V)
    return V
def carrier(T,n,reverse=False):
    for i in (range(n-1,0,-1)if reverse else range(1,n)):
        U=toggle(T,i)
        assert toggle(U,i)==T
        T=U
    return T
def erase(U,n):
    return tuple(R for A in U if (R:=tuple(z for z in A if z<n)))
def K(T):
    return rectify(tuple(tuple(z-1 for z in R)for R in T[1:]+(strip(T[0],1),)))
def D(T,n):
    return erase(carrier(T,n),n)
def atoms(T,mu,k):
    # For this T the horizontal strip is forced after reflecting.
    if not mu:return not T
    if not ksplit(T,mu,k):return False
    n=len(mu)
    U=carrier(T,n); B=erase(U,n)
    assert content(B)==mu[1:] and carrier(U,n,True)==T
    marks=[j for R in U for j,z in enumerate(R)if z==n]
    assert len(set(marks))==len(marks)==mu[0]
    return atoms(B,mu[1:],k)
def schedule(H):
    P=[]
    while len(P)<len(H):
        t=H[len(P)]
        P.extend([t]*(t-len(P)))
    return tuple(P),(1,)+H[1:]
def scale(T,m):return tuple(tuple(z for a in R for z in [a]*m)for R in T)
def test(s,k,expect,distinct=False):
    T=unpack(s);straight(T)
    mu=content(T);n=len(mu)
    assert mu==tuple(sorted(mu,reverse=True))and 0<mu[-1]<=mu[0]<=k
    H=tuple(min(n,i+k-a)for i,a in enumerate(mu,1));P,Q=schedule(H)
    ans=tuple(run(T,mu,A,True) for A in (H,P,Q))
    bits=tuple(int(q[0])for q in ans)
    assert bits==expect and bits[0]==bits[1]*bits[2]
    assert bits[0]==atoms(T,mu,k) and bits[1]==ksplit(T,mu,k)
    C=K(T);B=D(T,n)
    if distinct:assert C!=B
    Hp=tuple(a-1 for a in H[1:])
    assert run(C,mu[1:],Hp)==run(B,mu[1:],Hp)==bits[2]
    print(s,'k',k,'H/P/Q',''.join(map(str,bits)),'first_fail',tuple(q[1]for q in ans),'K',pack(C),'D',pack(B))
    if mu[0]==mu[1]:
        for m in (1,2,7,11):
            W=scale(T,m); A=((1,)+W[0],)+W[1:]
            U=scale(carrier(T,n),m)
            A2=carrier((U[0]+(n,),)+U[1:],n,True)
            for V in (A,A2):
                straight(V)
                a=content(V)
                assert a[0]==m*mu[0]+1 and a[1:]==tuple(m*z for z in mu[1:])
                assert run(K(V),a[1:],Hp)==run(D(V,n),a[1:],Hp)
            assert K(A)==scale(C,m)
            assert D(A2,n)==scale(B,m)
    return H,P,Q

if __name__=='__main__':
    assert __debug__
    assert test("11/2/3",3,(1,1,1))==((2,3,3),(2,2,3),(1,3,3))
    test("11/23",3,(0,1,0))
    test("112/2/3",3,(0,0,1))
    test("15/27/3/4/6",2,(1,1,1),True)
    test("1117/2299/33/44/55/66/78/8",4,(1,1,1),True)
    test("112/267/3/4/5",3,(0,0,1),True)
    T=unpack("14/25/3/6/7");straight(T)
    H=(3,3,3,5,7,7,7);P,Q=schedule(H)
    trace=[run(T,content(T),A,True)for A in(H,P,Q)]
    assert [a[0]for a in trace]==[False,True,True]
    print("weak-only obstruction",H,P,Q,"first_fail",tuple(a[1]for a in trace))
    print("PASS: the negative case is outside every partition schedule.")
