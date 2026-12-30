"""Convert published finite certificates to the simple proof format.
Based on the provided formal/lifted.py, formal/transform.py, exact/core.py
and exact/audit.py. Optional. The verifier needs no network access.
"""
from hashlib import sha256
import argparse
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations
import json,lzma
from pathlib import Path

"""Canonical reduction for reciprocal triples, compatible with the December 2026 finite table."""
from collections import defaultdict
from math import isqrt, gcd


def edges(n):
    for v in range(2, isqrt(n) + 1):
        for u in range(1, v):
            if gcd(u, v) != 1:
                continue
            for k in range(1, n // (v * (u + v)) + 1):
                yield k * u * v, k * u * (u + v), k * v * (u + v)


def simplify(family):
    g = set(map(frozenset, family))
    chosen = set()
    while g:
        if frozenset() in g:
            raise ValueError('Unsatisfiable')
        units = {next(iter(e)) for e in g if len(e) == 1}
        chosen |= units
        g = {e for e in g if not e & units}
        g = {e for e in g if not any(e - {v} in g for v in e)}
        neighborhood = defaultdict(set)
        for e in g:
            for v in e:
                neighborhood[v].add(e)
        redundant = set()
        for v, through in neighborhood.items():
            for w in next(iter(through)):
                if through < neighborhood[w] or (w < v and through == neighborhood[w]):
                    redundant.add(v)
                    break
        if not redundant:
            break
        g = {e - redundant for e in g}
    return chosen, g


def split(g):
    around = defaultdict(list)
    for e in g:
        for v in e:
            around[v].append(e)
    groups = []
    while around:
        q = [next(iter(around))]
        part = set()
        while q:
            for e in around.pop(q.pop(), []):
                if e not in part:
                    part.add(e)
                    q.extend(e)
        groups.append(sorted(tuple(sorted(e)) for e in part))
    return sorted(groups, key=len, reverse=True)


def tiny(g):
    if not g:
        return set()
    return min(({v} | tiny([e for e in g if v not in e]) for v in g[0]), key=len)


def core(n):
    chosen, g = simplify(edges(n))
    main, *small = split(g)
    for block in small:
        chosen |= tiny(block)
    return chosen, main

def require(x,msg):
    if not x: raise ValueError(msg)

class Data(bytearray):
    def emit(self,n):
        require(type(n)==int and 0<=n<2**50,'bad unsigned number')
        while n>=32:
            self.append(80+n%32)
            n//=32
        self.append(48+n)

def numbers(data):
    v=shift=0
    for b in data:
        v|=(b&127)<<shift
        if b<128:
            yield v
            v=shift=0
        else:
            shift+=7
    require(shift==0,'incomplete integer')


def project(n,main):
    T=sorted(edges(n))
    g=set(map(frozenset,T))
    F=set()
    pi=list(range(n+1))
    while g:
        require(frozenset() not in g,'discarded whole edge')
        U={next(iter(e)) for e in g if len(e)==1}
        F.update(U)
        g={e for e in g if not e & U}
        g={e for e in g if not any(e-{x} in g for x in e)}
        stars=defaultdict(set)
        for e in g:
            for x in e:stars[x].add(e)
        reps={}
        for x,star in stars.items():
            candidates=set.intersection(*map(set,star))
            reps[x]=min(candidates,key=lambda y:(-len(stars[y]),y))
        if all(x==y for x,y in reps.items()):break
        require(all(reps[y]==y for y in reps.values()),'invalid projection')
        pi=[reps.get(v,v) for v in pi]
        g={frozenset(reps[v] for v in e) for e in g}
    H,*other=split(g)
    require(H==main,'core mismatch')
    rows=H+[(f,) for f in sorted(F)]+[e for a in sorted(other) for e in a]
    source={}
    for a,b,c in T:
        e=tuple(sorted({pi[a],pi[b],pi[c]}))
        source.setdefault(e,(a,b,c))
    require(set(rows)<=source.keys(),'missing witness')
    data='\n'.join(' '.join(map(str,l)) for l in [pi]+[(*source[e],*e) for e in rows])+'\n'
    return rows,data

def size_of_block(edges):
    @cache
    def aux(G):
        if not G:return 0
        return 1+min(aux(tuple(e for e in G if v not in e)) for v in G[0])
    return aux(tuple(edges))

class Rows:
    def __init__(self,base,extra,full):
        self.base=base
        self.extra=extra
        self.orig_index={e:i for i,e in enumerate(base)}
        self.dst_index={e:i for i,e in enumerate(full)}
        require(len(self.dst_index)==len(full),'duplicate projection')
        require(set(base)<=self.dst_index.keys(),'missing core edge')
        # Each original projected constraint starts as an elementary row.
        self.simple=[[i] for i in range(len(full))]
        self.lifts=[]
        self.remap={i:self.dst_index[e] for i,e in enumerate(base)}
        extra_lifts=[]
        for i,x in enumerate(extra,len(base)):
            if type(x)==dict and 'lift' in x:
                extra_lifts.append((i,x['lift']))
                continue
            js=self.odd(x)
            self.remap[i]=len(self.simple)
            self.simple.append(js)
        unused=[e for e in full if e not in self.orig_index]
        singles=[e for e in unused if len(e)==1]
        other=sorted(split([e for e in unused if len(e)>1]))
        self.bonus=[]
        self.offset=len(singles)
        self.bonus.extend(self.dst_index[e] for e in singles)
        difficult=[]
        for g in other:
            k=size_of_block(g)
            self.offset+=k
            if len(g)==3 and k==2 and max(Counter(v for e in g for v in e).values())<=2:
                self.bonus.append(len(self.simple))
                self.simple.append([self.dst_index[e] for e in g])
            else:difficult.append((g,k))
        for js in self.simple:
            require(js and max(Counter(v for i in js for v in full[i]).values())<=2,'bad group')
        for i,(p,signed,coeff) in extra_lifts:
            lhs=[self.remap[-s-1] for s in signed if s<0]
            rhs=[self.remap[s-1] for s in signed if s>0]
            K=[v for v,w in coeff for _ in range(w)]
            self.remap[i]=self.add(p,lhs,rhs,K)
        for g,k in difficult:
            self.bonus.extend(self.derive(g,k,(),sorted(set().union(*g))))
        self.bonus.sort()

    def odd(self,x):
        if type(x)==dict and set(x)=={'odd'}:
            return [self.remap[j] for j in x['odd']]
        require(type(x)==list,'unknown constraint')
        inside=[e for d in (2,3) for e in combinations(x,d) if e in self.orig_index]
        for trial in combinations(inside,3):
            if not set.intersection(*map(set,trial)):
                return [self.dst_index[e] for e in trial]
        raise ValueError('no implication')

    def add(self,p,I,J,K):
        r=len(self.simple)+len(self.lifts)
        self.lifts.append((p,I,J,K))
        return r

    def derive(self,g,k,no,free):
        """Produce a row of demand k with unit coefficients on free points,
        allowing up to k copies of each point known absent. Discharge each
        branch assumption when merging the two child rows."""
        if k==0:return []
        require(g and k>0,'insufficient block cost')
        remaining=[(set(e)-set(no),self.dst_index[e]) for e in g]
        if any(not s for s,_ in remaining):
            return [next(i for s,i in remaining if not s)]*k
        packed=[];V=set()
        for s,i in sorted(remaining,key=lambda t:(len(t[0]),t[1])):
            if V.isdisjoint(s):
                packed.append(i);V.update(s)
                if len(packed)==k:return packed
        deg=Counter(x for s,_ in remaining for x in s)
        v=min(deg,key=lambda x:(-deg[x],x))
        new=[x for x in free if x!=v]
        lhs=self.derive(g,k,no+(v,),new)
        rhs=self.derive([e for e in g if v not in e],k-1,no,new)
        return [self.add(v,lhs,rhs,new+list(no)*k)]

def serialize(name,src,B=None,check=False):
    meta,blob=lzma.decompress(Path(src).read_bytes()).split(b'\n',1)
    n,k,conditions,extra=json.loads(meta)
    require(not conditions and name=='b'+str(n),'conditioned or mislabelled tree')
    fixed,base=core(n)
    def save(suffix,data):
        target=here/(name+suffix)
        if isinstance(data,str):data=data.encode()
        if check:require(target.read_bytes()==data,f'mismatch {target}')
        else:target.write_bytes(data)
    if B is None:
        full,proof=project(n,base)
        save('-projection.txt',proof)
    else:full=list(map(tuple,json.loads(Path(B).read_text())))
    combo=Rows(base,extra,full)
    require(combo.offset==len(fixed),'offset wrong')
    out=Data()
    put=out.emit
    def putList(xs):
        put(len(xs))
        for x in xs:put(x)
    put(len(combo.simple))
    for js in combo.simple:putList(js)
    put(len(combo.lifts))
    for p,I,J,K in combo.lifts:
        put(p);putList(I);putList(J);putList(K)
    stream=numbers(blob);read=lambda:next(stream)
    leaves=terms=depth=0
    def tree(level=0):
        nonlocal leaves,terms,depth
        depth=max(depth,level)
        token=read()
        if token>1:
            put(token);tree(level+1);tree(level+1);return
        leaves+=1;put(1)
        if token==0:
            put(0);put(1);put(combo.remap[read()]);put(1)
            terms+=1;return
        scale,count=read(),read()
        j=-1;items=[]
        for _ in range(count):
            j+=read()
            items.append(combo.remap[j])
        pairs=[(j,read()) for j in items]+[(j,0) for j in combo.bonus]
        put(scale);put(len(pairs))
        prev=0
        for j,w in sorted(pairs):
            put(j-prev);put(w);prev=j
        terms+=len(pairs)
    tree()
    require(next(stream,None) is None,'trailing integers')
    save('-proof.txt',out)
    print(name,'N',n,'cap',k+len(fixed),'offset',len(fixed),'conditions',conditions,
        'range',1+max(max(x) for x in full),'rows',len(full),len(combo.simple),'lift',len(combo.lifts),
        'leaves',leaves,'depth',depth,'terms',terms,'bytes',len(out),flush=True)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('folder',type=Path)
    cli.add_argument('--check',action='store_true')
    args=cli.parse_args()
    source=Path(__file__).resolve().parent
    here=source.parent/'formal'/'runs'
    manifest=json.loads((source/'sources.json').read_text('utf-8'))
    for f,h in manifest.items():
        require(sha256((args.folder/f).read_bytes()).hexdigest()==h,f)
    tab=json.loads((args.folder/'table.json').read_bytes())
    for f in manifest:
        if not f.endswith('.xz'):continue
        n=int(f[:-3])
        lower=next(r[4] for r in tab if r[1]==n-1)
        witness=here/f'b{n}.json'
        if args.check:require(json.loads(witness.read_bytes())==lower,'lower')
        else:witness.write_bytes(json.dumps(lower).encode('ascii'))
        serialize(f'b{n}',args.folder/f,check=args.check)
