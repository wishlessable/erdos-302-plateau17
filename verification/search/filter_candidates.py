"""Optional fast triage of incomplete CRT rows. No result relies on this search."""
import sys, os, json, time, math
from collections import Counter
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from near import ep, pool, factor
from flint import fmpz
def spaced(m, fs):
    d={1}
    for a in fs:
        d.update([v*a for v in d])
    v=sorted(d)
    return all(a*2*m<=b for a,b in zip(v,v[1:]))
def strict(m, fs):
    for a in fs:
        if a<=2*m:return False
        m*=a
    return True

def triage(n,ms,mask,stages=(30,41,52,0),general=False):
    ready={}
    pending=[(0.,j,(n+j)//m,[]) for j,m in enumerate(ms) if mask>>j&1]
    for bits in stages:
        new=[]
        for _,j,rest,known in sorted(pending,key=lambda e:(e[0],-ms[e[1]])):
            m=ms[j];y=fmpz(rest)
            factors=y.factor_smooth(bits,0) if bits else y.factor()
            C=1
            for a,e in factors:
                if a.is_probable_prime():
                    known.extend([int(a)]*e)
                else:
                    C*=int(a)**e
            known.sort()
            if m*C*math.prod(known)!=n+j:raise ValueError('product')
            if not strict(m,known) and not (general and spaced(m,known)):return bits,None
            if C==1:
                ready[j]=known
                continue
            if not bits:raise ValueError('factorization not completed')
            # Partial necessary inequalities for a strictly superincreasing list.
            # If q is the largest prime in a valid list then q^2>2*(n+j).
            # Peel known such q's. For the rest, q must be an unknown prime.
            # Insertion below a known p is impossible if p <= x*(x+1),
            # x = 2*m times the preceding product. At least two primes remain.
            v=(n+j);z=len(known)
            while z and known[z-1]**2>2*v:
                z-=1
                v//=known[z]
            x=2*m
            for p in known[:z]:
                if p>x*(x+1):break
                x*=p
            if not general and C*C<=2*v*x*x:return bits,None
            new.append((math.log(C*C/(2*v*x*x)),j,C,known))
        if not new:return bits,ready
        pending=new
    return -1,False

def finish(ms,n,t,rows,general=False):
    k=len(ms)
    for j,m in enumerate(ms):
        if j not in rows:rows[j]=factor((n+j)//m)
        F=rows[j]
        if math.prod(F)*m!=n+j or not (strict(m,F) or (general and spaced(m,F))):
            raise ValueError((j,m,n,F))
    print('HIT',k,n-1,'t',t,flush=True)
    dest=Path(f'sol{k}_{t}.json')
    out=dict(start=n-1,rows=[[m,*rows[j]] for j,m in enumerate(ms)],neighbors=[None,None])
    dest.write_text(json.dumps(out),encoding='ascii')
    ends=[ep(n-1),ep(n+k)]
    out['neighbors']=ends
    dest.write_text(json.dumps(out),encoding='ascii')
    print('EXACT' if all(ends) else 'candidate',dest,ends,flush=True)
    return all(ends)

if __name__=='__main__':
    tic=time.perf_counter();stats=Counter()
    for src in sys.argv[1:]:
        for count,t,mask,n,ms in pool(src):
            bits,r=triage(n,ms,mask,general=True)
            stats[bits]+=1
            print(count,t,bits,r is not None,round(time.perf_counter()-tic,2),flush=True)
            if r is not None:finish(ms,n,t,r,general=True)
    print(stats,flush=True)
