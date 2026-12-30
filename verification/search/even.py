from pathlib import Path
from math import prod,isqrt,gcd
from itertools import product
import sys,time,json,bisect
sys.path.insert(0,str(Path(__file__).resolve().parent/'pylibs'))
import gmpy2 as gp
from incidence import incident
from local import primes
import functools
@functools.lru_cache(200000)
def pf(z):
    if z<=1:return ()
    if gp.is_prime(z):return (z,)
    i=2
    while i*i<=z:
        if z%i==0:return (i,)+pf(z//i)
        i+=1
    return (z,)
def first(a):
    r=[1]
    from collections import Counter
    for p,k in Counter(pf(a)).items():
        r.extend([v*p**e for v in r for e in range(1,2*k+1)])
    return min([d/a for d in r if d>a and d!=2*a]+[4. if a%2==0 else 1e30])
def template(p,s):
    d=2*p-s;j=2*d-p;h=(s-p)//6
    n=2*p*s;x=s*d;y=2*p*d
    F=[(j,2*d),(4*h,3*s),(4*h,3*p)]
    if j<=0 or (s-p)%6 or not h:return
    B=[b*c for b,c in F]
    old=set(incident(x,n-1,pf(x)))|set(incident(y,n-1,pf(y)))
    if not all(set(B).intersection(e) for e in old):return
    lo,hi=1.,1e9
    for b,c in F:
        H=n/(b*c)
        if H<=2:return
        r=c/b
        lo=max(lo,r/(H-1),r*(H/(first(b)-1)-1))
        hi=min(hi,r*(H-1))
        if H+1>first(c):hi=min(hi,r*(first(c)-1)/(H+1-first(c)))
        if lo>=hi:return
    return n,x,y,F,lo,hi
def valid(data,U,V,prime_only=True):
    n,x,y,F,lo,hi=data;B=U*V;n*=B;x*=B;y*=B
    centers=[a*b*B for a,b in F]
    ps=pf(U)+pf(V)
    forms=[a*U+b*V for a,b in F]
    if prime_only and not all(gp.is_prime(z) for z in forms):return
    for z in (x,y):
        if any(set(centers).isdisjoint(e) for e in incident(z,n-1,pf(z//B)+ps)):return
    used={x,y,n};proof=[]
    for (a,b),C,l in zip(F,centers,forms):
        m=a*U*l;e=b*V*l
        if m>=n or e>=n or m==e or not used.isdisjoint({C,m,e}):return
        used.update([C,m,e])
        f,g=pf(a)+pf(U)+pf(l),pf(b)+pf(V)+pf(l)
        if any(sum(1 for _ in incident(z,n-1,pp))!=1 for z,pp in ((m,f),(e,g))):return
        proof.append([C,m,e,f,g])
    return dict(n=n,x=x,y=y,crowns=proof,xf=pf(x//B)+ps,yf=pf(y//B)+ps)
def run(max_s,max_v,bound,lower=61,avoid=1):
    S=primes(max_s);pSet=set(S)
    Q=primes(12*max_v+100)
    best=bound;t=time.perf_counter();cases=look=0
    for s in S:
        if s<=lower or avoid%s==0:continue
        for h in range(1,s//18+1):
            p=s-6*h;d=s-12*h;j=s-18*h
            if p<=lower or p not in pSet or avoid%p==0:continue
            if h!=1 and h not in pSet:continue
            if d not in pSet or j not in pSet:continue
            data=template(p,s)
            if not data:continue
            n,x,y,F,lo,hi=data
            if n*lower**2*lo>best:continue
            cases+=1
            if cases<10:print('template',p,s,h,lo,hi,flush=True)
            for V in Q:
                if V<=lower or avoid%V==0:continue
                if V>max_v or n*V*V*lo>best:break
                L=bisect.bisect_right(Q,V*lo)
                R=bisect.bisect_left(Q,min(V*hi,best//(n*V)+1))
                for U in Q[L:R]:
                    if n*U*V>=best:break
                    look+=1
                    if not (U-V)%3 or avoid%U==0:continue
                    w=valid(data,U,V)
                    if w:
                        w.update(dict(s=s,p=p,U=U,V=V))
                        best=n*U*V
                        print('HIT',best,p,s,h,U,V,'time',time.perf_counter()-t,flush=True)
                        with open('even-hits.jsonl','a') as f:print(json.dumps(w),file=f)
    print('done',cases,look,best,time.perf_counter()-t,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
