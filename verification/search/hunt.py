"""Stream sieve hits through a second factorization pass. Discovery only."""
from pathlib import Path
import re,time,sys,subprocess,math,json,os
sys.path.insert(0,str(Path(__file__).resolve().parent))
from near import factor,ep,chain
def hunt(path,lo,hi,cap,threads,need,out,scan=None):
    start=time.perf_counter()
    a,d,*ms=map(int,Path(path).read_text().splitlines()[0].split())
    k=len(ms)
    if scan is None:scan=Path('scan_tail.exe' if os.name=='nt' else 'scan_tail').resolve()
    hits=near=good=failed=0
    with open(out+'.sieve','w') as log:
        proc=subprocess.Popen([str(scan),str(path),'1',str(lo),str(hi),str(cap),str(threads),'100000'],stdout=subprocess.PIPE,text=True,bufsize=1)
        try:
            for line in proc.stdout:
                log.write(line)
                if line.startswith('# next='):log.flush()
                r=re.match(r'# NEAR (\d+) t=(\d+) N=(\d+) bitset=(\d+)',line)
                if r:
                    misses,t,n,mask=map(int,r.groups())
                    if n!=a+t*d:raise ValueError('CRT')
                    near+=1
                elif line.startswith('# FOUND t='):
                    t=int(re.search(r't=(\d+)',line)[1]);n=a+t*d;mask=0;misses=0
                else:continue
                if near%200==199:print('near',near,'t',t,'hit',hits,'exact candidates',good,'time',round(time.perf_counter()-start,1),flush=True)
                rows={};ok=True
                # Test the unresolved quotients before factoring already certified rows.
                for j in sorted((j for j in range(k) if mask>>j&1),key=lambda j:-ms[j]):
                    f,b=chain(n+j,ms[j])
                    if not b:
                        ok=False
                        break
                    rows[j]=[ms[j],*f]
                if not ok:continue
                hits+=1
                print('HIT',n-1,k,'t',t,'extra',misses,'time',round(time.perf_counter()-start,2),flush=True)
                for j,m in enumerate(ms):
                    if j in rows:continue
                    f,b=chain(n+j,m)
                    if not b:raise ValueError(('factor',n,j,m,f))
                    rows[j]=[m,*f]
                ends=[ep(n-1),ep(n+k)]
                sol='sol'+str(k)+'_'+str(t)+'.json'
                record=dict(start=n-1,rows=[rows[j] for j in range(k)],neighbors=ends)
                Path(sol).write_text(json.dumps(record))
                if all(ends):
                    good+=1;print('EXACT',sol,ends,flush=True)
                else:print('candidate',sol,ends,flush=True)
                if good>=need:
                    proc.terminate()
                    break
        finally:
            if proc.poll() is None:proc.terminate()
            code=proc.wait()
            if code!=0 and good<need:raise RuntimeError(('scan error',code))
    print('done',near,hits,good,'seconds',time.perf_counter()-start,flush=True)
if __name__=='__main__':
    args=sys.argv
    hunt(args[1],*map(int,args[2:7]),args[7],args[8] if len(args)>8 else None)
