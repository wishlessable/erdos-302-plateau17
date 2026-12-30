"""Untrusted search for the five conditional covers used for the base 2183."""
from pathlib import Path
import json,sys,os,time
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parent))
import fastcover as fc
from fastcover import Data
groups={'pair':[330,555]}
for i,(u,v) in enumerate(product([330,780],[234,396])):
    groups[f'no{i}']=[572,1230,558,u,v]
class Solver(fc.Search):
    def __init__(self,folder,no,cap):
        src=(folder/'b2183-projection.txt').read_text(encoding='utf-8')
        B=[tuple(map(int,line.split()[3:])) for line in src.splitlines()[1:]]
        fc.project=lambda _: (B,src)
        super().__init__(3119,381,folder)
        self.caprows=cap
        for v in no:self.lp.changeColBounds(v,0,0)
    def cuts(self,x,budget=200):
        if len(self.rows)>=self.caprows:return 0
        return super().cuts(x,budget if budget>50 else 16)
    def run_case(self,name,no):
        self.visit(set(),set(no),0)
        out=Data();out.put(len(self.groups))
        for g in self.groups:out.seq(g)
        out.put(0);out.extend(self.tree)
        (self.folder/f'{name}.txt').write_bytes(out)
        print('DONE',name,no,'nodes',self.calls,'leaves',self.leaves,'depth',self.depth,'bytes',len(out),'time',time.perf_counter()-self.t,flush=True)
if __name__=='__main__':
    folder=Path(sys.argv[1])
    for name in sys.argv[2:]:
        no=groups[name]
        print('start',name,no,flush=True)
        Solver(folder,no,7500).run_case(name,no)
