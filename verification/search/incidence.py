"""Exact reciprocal-triple incidence calculations for candidate selection only."""
from math import prod,gcd
from pathlib import Path
from itertools import product
from collections import Counter
from functools import lru_cache
import os,subprocess,json,sys
tool=os.environ.get('FACTOR',r'C:\Program Files\Git\usr\bin\factor.exe' if os.name=='nt' else 'factor')
@lru_cache(None)
def factor(x):
    r=tuple(map(int,subprocess.check_output([tool,str(x)],text=True,timeout=30).split()[1:]))
    if prod(r)!=x:raise ValueError('bad factorization')
    return r
def divisors2(primes):
    return map(prod,product(*[tuple(p**i for i in range(2*n+1)) for p,n in Counter(primes).items()]))
def incident(x,n,F=None):
    F=factor(x) if F is None else F
    for d in divisors2(F):
        if d<=x or d>x+n:continue
        e=x*x//d
        if x+d<=n:yield (x,x+e,x+d)
        if d>2*x:yield (x-e,x,d-x)
        elif d<2*x:yield (x-e,d-x,x)
def find(N):
    F=factor(N);top=list(incident(N,N,F))
    print('top',N,F,len(top),flush=True)
    for a,b,c in sorted(top):
        for v in [a,b]:
            fac=factor(v)
            es=sorted(incident(v,N-1,fac))
            print(v,fac,'height %.2f'%(N/v),'deg',len(es),'least / mid / max',[sum(r[i]==v for r in es) for i in range(3)],flush=True)
if __name__=='__main__':
    s=json.load(open(sys.argv[1]))
    for n in [s['start'],s['start']+len(s['rows'])+1]:find(n)
