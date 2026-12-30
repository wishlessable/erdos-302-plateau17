"""Optional command-line discovery tool. Verification has no FLINT dependency."""
import sys, os, subprocess, time, re, math, json
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parent))
from filter_candidates import triage, finish
from near import pool

def review(items,kneed,precheck,skip):
    tic=time.perf_counter(); stats=Counter();good=seen=0
    for cnt,t,mask,n,ms in items:
        if t in skip:continue
        stages=(30,41) if precheck else (30,41,52,0)
        bits,r=triage(n,ms,mask,stages=stages,general=True)
        seen+=1; stats[bits]+=1
        if r is False:
            print('DEFER',t,mask,cnt,flush=True)
        elif r is not None and finish(ms,n,t,r,True):
            good+=1
            if good>=kneed:break
        if seen%100==0:print('at',t,'seen',seen,'seconds',round(time.perf_counter()-tic,2),'count',stats,flush=True)
    print('done',seen,stats,good,round(time.perf_counter()-tic,2),flush=True)

def run(file,begin,end,cap,threads,out,scanner):
    a,d,*ms=map(int,Path(file).read_text().split())
    proc=subprocess.Popen([scanner,file,'1',str(begin),str(end),str(cap),str(threads),'100000'],
                          stdout=subprocess.PIPE,text=True,bufsize=1)
    try:
        with open(out+'.sieve','w') as log:
            for line in proc.stdout:
                log.write(line)
                if line.startswith('# next='):log.flush()
                r=re.match(r'# NEAR (\d+) t=(\d+) N=(\d+) bitset=(\d+)',line)
                if r:
                    cnt,t,n,u=map(int,r.groups())
                    if n!=a+t*d:raise ValueError('CRT')
                    yield cnt,t,u,n,ms
                elif line.startswith('# FOUND t='):
                    t=int(re.search(r't=(\d+)',line)[1])
                    yield 0,t,0,a+t*d,ms
            if proc.wait():raise RuntimeError('sieve failure')
    finally:
        if proc.poll() is None:proc.terminate()
        proc.wait()
if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    parser.add_argument('--skip',type=Path,nargs='+',default=[])
    parser.add_argument('--deferred',type=Path)
    parser.add_argument('--precheck',action='store_true')
    parser.add_argument('--need',type=int,default=1)
    parser.add_argument('--scan',type=Path)
    parser.add_argument('--start',type=int,default=0)
    parser.add_argument('--end',type=int)
    parser.add_argument('--cap',type=int,default=12000000)
    parser.add_argument('--threads',type=int,default=1)
    parser.add_argument('--out',default='replay')
    opts=parser.parse_args()
    skip={t for p in opts.skip for _,t,*_ in pool(p)}
    if opts.scan is not None:
        if opts.end is None:parser.error('provide --end')
        items=run(str(opts.input),opts.start,opts.end,opts.cap,opts.threads,opts.out,str(opts.scan.resolve()))
    else:items=pool(opts.input)
    if opts.deferred:
        allowed={int(l.split()[1]) for l in opts.deferred.read_text().splitlines() if l.startswith('DEFER ')}
        items=(rec for rec in items if rec[1] in allowed)
    review(items,opts.need,opts.precheck,skip)
