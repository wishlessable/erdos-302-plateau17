"""Create finite, integer-only proof inputs for a single jump base.

The LP solver suggests trees and weights. Every strict inequality is checked
with integers before output, then checked independently in Python and Lean.
Usage: python cover.py <output-folder> <m> [<m> ...]
Inputs: a witness b<m>.json for the omitted labels in [1,m-1].
"""
from collections import Counter,defaultdict
from pathlib import Path
from itertools import combinations
from math import gcd,isqrt
import sys, time, json, heapq
sys.path.insert(0,str(Path(__file__).resolve().parent/'pylibs'))
import numpy as np
import highspy as hs

def triples(n):
    for v in range(2,isqrt(n)+1):
        for u in range(1,v):
            if gcd(u,v)!=1:continue
            for w in range(1,n//(v*(v+u))+1):
                yield w*u*v,w*u*(v+u),w*v*(v+u)

def project(n):
    # Preserve at least one preimage triple for each projected row.
    T=sorted(triples(n))
    rows=set(map(frozenset,T))
    pi=list(range(n+1));units=set()
    while rows:
        single={x for e in rows if len(e)==1 for x in e}
        units.update(single)
        rows={e for e in rows if not e&single and not any(e-{x} in rows for x in e)}
        stars=defaultdict(set)
        for e in rows:
            for x in e:stars[x].add(e)
        rep={x:min(set.intersection(*map(set,s)),key=lambda y:(-len(stars[y]),y))
             for x,s in stars.items()}
        if all(x==y for x,y in rep.items()):break
        pi=[rep.get(x,x) for x in pi]
        rows={frozenset(rep[x] for x in e) for e in rows}
    full=sorted(tuple(sorted(e)) for e in rows)+[(x,) for x in sorted(units)]
    source={}
    for e in T:source.setdefault(tuple(sorted({pi[x] for x in e})),e)
    text=''.join(' '.join(map(str,row))+'\n' for row in [pi]+[source[e]+e for e in full])
    return full,text

class Data(bytearray):
    def put(self,a):
        if not 0<=a<2**50:raise ValueError(a)
        while a>=32:
            self.append(80+a%32);a//=32
        self.append(48+a)
    def seq(self,L):
        self.put(len(L))
        for i in L:self.put(i)

class Search:
    def __init__(self,n,cap,folder,limit=100000):
        self.n=n;self.cap=cap;self.folder=folder;self.limit=limit
        self.t=time.perf_counter();self.calls=self.leaves=self.depth=0
        self.base,text=project(n)
        (folder/f'b{n}-projection.txt').write_bytes(text.encode())
        self.index={e:i for i,e in enumerate(self.base)}
        self.rows=[];self.known=set();self.groups=[]
        self.V=sorted(set().union(*self.base));self.deg=Counter(x for e in self.base for x in e)
        self.lp=hs.Highs()
        for k,v in [('output_flag',False),('presolve','off'),('solver','simplex'),('threads',1),('simplex_strategy',1)]:
            self.lp.setOptionValue(k,v)
        k=n+1
        self.lp.addCols(k,np.ones(k),np.zeros(k),np.ones(k),0,[],[],[])
        for i in range(len(self.base)):self.add([i])
        self.loaded=0
        self.tree=Data()
    def add(self,ids):
        c=Counter(v for j in ids for v in self.base[j])
        if max(c.values())>2:return False
        key=(tuple(sorted(c)),(len(ids)+1)//2)
        if key in self.known:return False
        self.rows.append(key)
        self.groups.append(ids)
        self.known.add(key)
        return True
    def flush(self):
        rows=self.rows[self.loaded:]
        if not rows:return
        ii=[];starts=[];cost=[]
        for e,d in rows:
            starts.append(len(ii));ii.extend(e);cost.append(d)
        self.lp.addRows(len(rows),cost,np.full(len(rows),hs.kHighsInf),len(ii),starts,ii,np.ones(len(ii)))
        self.loaded=len(self.rows)
    def solve(self):
        self.flush()
        self.lp.run();self.calls+=1
        if self.lp.getModelStatus()!=hs.HighsModelStatus.kOptimal:raise ValueError(self.lp.getModelStatus())
        return self.lp.getObjectiveValue(),self.lp.getSolution()
    def cuts(self,x,budget=200):
        # A short odd cycle of hyperedges in which labels occur at most twice.
        # Edge lengths count shared labels with half weight on each incident edge.
        adj=defaultdict(dict)
        for i,e in enumerate(self.base):
            if len(e)<2:continue
            w=2*sum(x[v] for v in e)-1
            for u,v in combinations(e,2):
                c=max(0.,w-x[u]-x[v])
                if c>=.999999:continue
                if v not in adj[u] or adj[u][v][0]>c:
                    adj[u][v]=adj[v][u]=(c,i)
        found={}
        for start in sorted(adj):
            if x[start]<1.e-6 or x[start]>.999999:continue
            # Paths of differing parity to the same vertex give an odd walk.
            dist={(start,0):0.};paths={(start,0):()}
            heap=[(0.,start,0)]
            while heap:
                d,v,b=heapq.heappop(heap)
                if d>dist[v,b]+1e-8:continue
                p=paths[v,b]
                if len(p)>=9:continue
                for u,(c,i) in adj[v].items():
                    if u<start or (p and i==p[-1]):continue
                    a=d+c
                    if a>=.999999:continue
                    if a+dist.get((u,b),1.)<.999999:
                        ids=tuple(sorted(p+(i,)+paths[u,b]))
                        if len(ids)>=3 and len(set(ids))==len(ids):
                            found[ids]=a+dist[u,b]
                    if a<dist.get((u,1-b),.5)-1e-8:
                        dist[u,1-b]=a;paths[u,1-b]=p+(i,)
                        heapq.heappush(heap,(a,u,1-b))
        n=0
        for ids in sorted(found,key=lambda i:(found[i],len(i),i)):
            if self.add(ids):
                n+=1
                if n>=budget:break
        return n
    def bound(self,terms,scale,yes,no):
        # Integer dual objective, even if the basis is numerically degenerate.
        loads=defaultdict(int);target=scale*len(yes)
        for i,w in terms:
            support,d=self.rows[i];target+=d*w
            for x in support:loads[x]+=w
        return target-sum((w if v in yes else max(0,w-scale)) for v,w in loads.items() if v not in no)>self.cap*scale
    def emit(self,terms,s):
        self.leaves+=1
        t=self.tree;t.put(1);t.put(s);t.put(len(terms))
        prev=0
        for i,w in terms:
            t.put(i-prev);t.put(0 if w==s else w);prev=i
    def leaf(self,sol,yes,no):
        selected=[(i,w) for i,w in enumerate(sol.row_dual) if w>1e-8]
        for s in [1,2,6,60,4096,10**8]:
            terms=[(i,m) for i,w in selected if (m:=round(w*s))>0]
            if self.bound(terms,s,yes,no):
                self.emit(terms,s);return True
        return False
    def visit(self,yes,no,depth):
        self.depth=max(depth,self.depth)
        if depth>=95 or self.calls>self.limit:raise RuntimeError('node limit')
        if no:
            for i,(e,d) in enumerate(self.rows):
                if len(e)<d+len(no) and sum(v not in no for v in e)<d:
                    self.emit([(i,1)],0);return
        for _ in range(14 if not depth else 2):
            obj,sol=self.solve()
            if obj>self.cap+1e-7 and self.leaf(sol,yes,no):return
            if _==(13 if not depth else 1) or not self.cuts(sol.col_value,200 if not depth else 36):break
        x=sol.col_value
        candidates=[i for i in self.V if 1e-5<x[i]<.99999]
        if not candidates:raise ValueError(('integral counterexample',self.n,obj,[v for v in self.V if x[v]>.5]))
        v=max(candidates,key=lambda i:(x[i]*(1-x[i]))**.7*self.deg[i])
        if not depth or (self.leaves and self.leaves%250==0):
            print('node',self.n,'lp',round(obj,7),'cap',self.cap,'rows',len(self.rows),'leaves',self.leaves,
                  'depth',depth,'split',v,'seconds',round(time.perf_counter()-self.t,3),flush=True)
        self.tree.put(v+1)
        self.lp.changeColBounds(v,0,0)
        self.visit(yes,no|{v},depth+1)
        self.lp.changeColBounds(v,1,1)
        self.visit(yes|{v},no,depth+1)
        self.lp.changeColBounds(v,0,1)
    def run(self):
        self.visit(set(),set(),0)
        out=Data();out.put(len(self.groups))
        for g in self.groups:out.seq(g)
        out.put(0)
        out.extend(self.tree)
        (self.folder/f'b{self.n}-proof.txt').write_bytes(out)
        print('DONE',self.n,'cap',self.cap,'calls',self.calls,'leaves',self.leaves,'depth',self.depth,'bytes',len(out),
              'seconds',round(time.perf_counter()-self.t,3),flush=True)

def prove(folder,n):
    omitted=json.loads((folder/f'b{n}.json').read_text())
    if not all(set(e).intersection(omitted) for e in triples(n-1)):raise ValueError('witness')
    Search(n,len(omitted),folder).run()

if __name__=='__main__':
    for n in sys.argv[2:]: prove(Path(sys.argv[1]),int(n))
