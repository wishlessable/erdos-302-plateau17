"""Search for a packing and cover with equal cardinality on a small neighbourhood."""
from collections import defaultdict,Counter
from itertools import chain
from functools import lru_cache
from math import gcd,prod,isqrt
from pathlib import Path
import sys,time,json
def primes(n):
    b=bytearray([1])*(n+1);b[:2]=b'\0\0'
    for j in range(2,isqrt(n)+1):
        if b[j]:b[j*j:n+1:j]=b'\0'*((n-j*j)//j+1)
    return [i for i in range(n+1) if b[i]]
def triples(n):
    for v in range(2,isqrt(n)+1):
        for u in range(1,v):
            if gcd(u,v)>1:continue
            for k in range(1,n//(v*(v+u))+1):yield k*u*v,k*u*(v+u),k*v*(v+u)
def generate(lim,products):
    ret=defaultdict(list)
    if products:
        ahead=primes(lim//max(1,min(products))//47+10)
        for h in products:
            for i,p in enumerate(ahead):
                if p<67:continue
                if h*p>lim:break
                if h>1 and h*p<=lim and p<=2*h:ret[h*p].append(h)
                if h*p*p>lim:break
                for q in ahead[i+1:]:
                    n=h*p*q
                    if n>lim or q>2*h*p:break
                    ret[n].append(h)
    else:
        for x,y,n in triples(lim):ret[n].append(0)
    return ret
class Local:
    def __init__(self,n,A,L=5,depth=8,budget=1000):
        self.n=n;self.A=A;self.L=L;self.depth=depth;self.budget=budget
        self.domain={};self.calls=0;self.history=[]
        self.seen=set()
    def options(self,c):
        if c in self.domain:return self.domain[c]
        O=[]
        for F in self.A.get(c,()):
            a,b=[u for u in F if u!=c]
            if max(len(self.A[a]),len(self.A[b]))>self.L:continue
            needs=tuple(e for x in (a,b) for e in self.A[x] if c not in e)
            if any(len(set(e)-set(F))==0 for e in needs):continue
            O.append((len(needs),c,F,needs))
        self.domain[c]=O
        return O
    def visit(self,used,centers,pending):
        self.calls+=1
        if not pending:return self.history[:]
        if len(centers)>=self.depth:return
        if self.calls>self.budget:return
        # Pick the unresolved edge with fewest feasible attachments.
        key=tuple(sorted((c,F) for c,F in self.history))
        if key in self.seen:return
        self.seen.add(key)
        branches=None
        for e in pending:
            cand=[]
            for v in e:
                if v in used:continue
                for t in self.options(v):
                    if not used.isdisjoint(t[2]):continue
                    cand.append(t)
            if not cand:return
            if branches is None or len(cand)<len(branches):
                branches=cand
                if len(cand)==1:break
        for _,c,F,add in sorted(branches):
            self.history.append((c,F))
            CC=centers|{c}
            work={e for e in chain(pending,add) if CC.isdisjoint(e)}
            if not work:return self.history[:]
            result=self.visit(used.union(F),CC,work)
            if result:return result
            self.history.pop()
            if self.calls>self.budget:return
    def check(self):
        for F in self.A.get(self.n,()):
            other=[x for x in F if x!=self.n]
            if max(len(self.A[x]) for x in other)>self.L:continue
            self.history=[(self.n,F)]
            todo={e for x in other for e in self.A[x] if self.n not in e}
            r=self.visit(set(F),{self.n},todo)
            if r:return r
        return None
def main(lim,L,depth,budget,H):
    t=time.perf_counter();P=generate(lim,H)
    if not H:P={m:x for m,x in P.items() if gcd(m,2*3*5*7*11*13)==1}
    A=defaultdict(list);calls=0;stats=Counter()
    E=sorted(triples(lim),key=lambda e:e[2]);j=0
    print('start',lim,len(E),len(P),L,depth,budget,flush=True)
    for i,n in enumerate(sorted(P)):
        while j<len(E) and E[j][2]<=n:
            for v in E[j]:A[v].append(E[j])
            j+=1
        if not A.get(n):continue
        q=Local(n,A,L,depth,budget)
        r=q.check()
        calls+=q.calls
        key='skip' if q.calls==0 else 'simple' if q.calls==1 else 'limit' if q.calls>budget else 'exhausted'
        stats[key]+=1
        if r:
            stats['hit']+=1
            print('HIT',n,P[n],len(r),r[:4],flush=True)
            with open('local-hits.jsonl','a') as f:print(json.dumps([n,r]),file=f)
        if i%2000==1999:print(i,n,stats,'sec',time.perf_counter()-t,flush=True)
    print('done',stats,calls,'sec',time.perf_counter()-t,flush=True)
if __name__=='__main__':
    a=list(map(int,sys.argv[1:]))
    main(*a[:4],a[4:])
