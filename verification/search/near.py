"""Offline conversion of close search hits. Verification remains certificate-based."""
from pathlib import Path
import sys,time,json,os,re,math,collections
sys.path.insert(0,str(Path(__file__).resolve().parent/'pylibs'))
from flint import fmpz
def factor(n):
    return sorted(int(p) for p,e in fmpz(n).factor() for _ in range(e))
def chain(n,m):
    F=factor(n//m)
    x=m
    ok=True
    for p in F:
        ok&=p>2*x
        x*=p
    return F,ok and x==n
def ep(n):
    P=factor(n)
    ds={1}
    for q in P:ds.update([q*x for x in ds])
    v=sorted(ds)
    if all(2*a<=b for a,b in zip(v,v[1:])):return [1,*P]
    v=P[:]
    while v and v[-1]>2*math.prod(v[:-1]):v.pop()
    m=math.prod(v)
    if m<=5:return [m,*P[len(v):]]
    return None
def pool(filename):
    lines=Path(filename).read_text(encoding='utf-8',errors='ignore').splitlines()
    if not lines:return
    a,d,*ms=map(int,lines[0][2:].split(' from=')[0].split())
    for i,s in enumerate(lines[1:]):
        r=re.match(r'# NEAR (\d+) t=(\d+) N=(\d+) bitset=(\d+)',s)
        if r:
            misses,t,n,u=map(int,r.groups())
            if n!=a+t*d:raise ValueError(t)
            yield misses,t,u,n,ms
        elif s.startswith('# FOUND t='):
            t=int(re.search('t=(\\d+)',s)[1]);yield 0,t,0,a+t*d,ms
def test(case,verbose=True):
    misses,t,u,n,ms=case;k=len(ms)
    res={}
    for j,m in enumerate(ms):
        if not (u>>j)&1:continue
        f,b=chain(n+j,m)
        if verbose:print(misses,t,j,m,f,b,flush=True)
        if not b:return False
        res[j]=[m,*f]
    print('HIT',n-1,k,'missed',misses,'t',t,flush=True)
    for j,m in enumerate(ms):
        if j in res:continue
        f,b=chain(n+j,m)
        if not b:raise ValueError(('factor',n,j,m,f))
        res[j]=[m,*f]
    ends=[ep(n-1),ep(n+k)]
    path=Path(f'sol{k}_{t}.json')
    path.write_text(json.dumps(dict(start=n-1,rows=[res[j] for j in range(k)],neighbors=ends)))
    print(path,ends,flush=True)
    return True
if __name__=='__main__':
    start=time.perf_counter()
    for filename in sys.argv[1:]:
        for case in sorted(pool(filename)):
            test(case);print(time.perf_counter()-start,flush=True)
