"""Rebuild old.txt from 2178.xz. Adapted from the supplied formal/transform.py."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import sys,json,lzma,itertools as it
sys.path.insert(0,str(Path(__file__).resolve().parent))
from convert_public import require,Data,numbers,core
def run(src,here,check):
    name="old"
    packed=src.read_bytes()
    require(sha256(packed).hexdigest()=="3b93d699ca83b6f5c6279b2f7aac09cfeb4a0db486a78990274a0d71c123a5b2","Unexpected 2178.xz")
    raw=lzma.decompress(packed)
    meta,blob=raw.split(b'\n',1)
    n,k,conditions,extra=json.loads(meta)
    require((n,k,conditions)==(2178,270,[]),"wrong source")
    _,base=core(n)
    full=[tuple(map(int,line.split()[3:])) for line in (here/"b2183-projection.txt").read_bytes().splitlines()[1:]]
    require(len(full)==2440,'unexpected projection')
    if name=='old':full += [(572,),(330,555)]
    index={e:i for i,e in enumerate(full)}
    base_index={e:i for i,e in enumerate(base)}
    remap=[]
    for e in base:
        if e in index: remap.append(index[e])
        else: remap.append(next(i for i,f in enumerate(full) if set(f)<=set(e)))
    def row(h):
        if h<len(base):return [remap[h]]
        rule=extra[h-len(base)]
        if type(rule)==dict and set(rule)=={'odd'}:
            return [remap[v] for v in rule['odd']]
        require(type(rule)==list,'unsupported cut')
        inside=[e for d in (2,3) for e in it.combinations(rule,d) if e in base_index]
        for triple in it.combinations(inside,3):
            if not set.intersection(*map(set,triple)):
                return [remap[base_index[e]] for e in triple]
        raise ValueError('no three-row implication')
    # The demands of the eight additional rows total 111. The first row
    # groups 95 doubled units with the three sides of one triangle.
    bonus=[list(range(2321,2416))*2+list(range(2416,2419))]
    bonus += [list(range(i,i+3)) for i in range(2419,2440,3)]
    ids=bonus+[row(i) for i in range(len(base)+len(extra))]
    for L in ids:
        require(max(Counter(x for j in L for x in full[j]).values())<=2,'multiplicity')
    out=Data()
    put=out.emit
    put(len(ids))
    for L in ids:
        put(len(L))
        for i in L:put(i)
    put(0)  # no lifts
    header_size=len(out)
    digits=numbers(blob)
    get=lambda:next(digits)
    nodes=leaves=terms=depth=0
    def parse(d):
        nonlocal leaves,nodes,terms,depth
        depth=max(depth,d)
        key=get()
        if key>1:
            put(key)
            nodes+=1
            parse(d+1)
            parse(d+1)
            return
        leaves+=1
        put(1)
        if key==0:
            put(0);put(1);put(get()+8);put(1)
            terms+=1
            return
        scale,count=get(),get()
        put(scale);put(count+8)
        for j in range(8):
            put(int(j!=0));put(0)
        jumps=[get() for _ in range(count)]
        for j,delta in enumerate(jumps):
            put(delta)
            put(get())
        terms+=count+8
    parse(0)
    require(next(digits,None) is None,'trailing numbers')
    dest=here/(name+'.txt')
    if check:require(dest.read_bytes()==out,'data mismatch')
    else:dest.write_bytes(out)
    print(name,'rows',len(ids),'leaves',leaves,'depth',depth,'terms',terms,'header',header_size,'bytes',len(out),flush=True)

if __name__=="__main__":
    run(Path(sys.argv[1]),Path(sys.argv[2]),"--check" in sys.argv)
