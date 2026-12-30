"""Collect CRT candidates from one or more complete or partial search logs.
This is a finite pass. A subsequent pass can resume from a plain text journal.
"""
import time,sys,os,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from filter_candidates import triage,finish
from near import pool
from collections import Counter
def run(base,report,sources,steps,shard,parts,want):
    a,d,*ms=map(int,Path(base).read_text().split())
    done={}
    if report.exists():
        for line in report.read_text().splitlines():
            key,res=line.split()[:2]
            done[int(key)]=res
    work={}
    for src in sources:
        for cnt,idx,mask,n,labels in pool(src):
            t,r=divmod(n-a,d)
            if r or labels!=ms or t<0:raise ValueError(('wrong progression',t))
            if (t//2)%parts!=shard:continue
            if t in done and (done[t]!='later' or steps[-1]):continue
            work[t]=(cnt,n,mask)
    tic=time.perf_counter();stats=Counter();good=0
    print('batch',len(ms),len(work),steps,shard,parts,flush=True)
    with report.open('a',encoding='utf-8') as f:
        for t,(cnt,n,mask) in sorted(work.items(),key=lambda p:(p[1][0],p[0])):
            w=time.perf_counter()
            bits,row=triage(n,ms,mask,stages=steps,general=True)
            status='later' if row is False else 'no' if row is None else 'hit'
            if status=='hit':
                if finish(ms,n,t,row,True):
                    status='exact';good+=1
            print(t,status,bits,cnt,round(time.perf_counter()-w,4),file=f,flush=True)
            stats[status if status!='no' else bits]+=1
            if sum(stats.values())%80==0:print('batch',t,stats,round(time.perf_counter()-tic,3),flush=True)
            if good>=want:break
    print('done',stats,round(time.perf_counter()-tic,3),flush=True)
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('progression',type=Path)
    p.add_argument('journal',type=Path)
    p.add_argument('inputs',type=Path,nargs='+')
    p.add_argument('--stages',type=int,nargs='+',default=[30,41,52,0])
    p.add_argument('--shard',type=int,default=0)
    p.add_argument('--parts',type=int,default=1)
    p.add_argument('--want',type=int,default=1)
    args=p.parse_args()
    run(args.progression,args.journal,args.inputs,args.stages,args.shard,args.parts,args.want)
