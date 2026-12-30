"""Create a sparse local exchange proof from explicit primes and witness triples."""
import importlib.util,json,sys,argparse
from pathlib import Path
spec=importlib.util.spec_from_file_location('emitter',Path(__file__).resolve().parent/'emit.py')
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
def as_set(nums):return '{'+', '.join(map(str,nums))+'}'
def render(search,lib,check=False,full=True):
    g.here=search
    g.args=argparse.Namespace(check=check)
    cache=search/'local_lucas.json'
    g.cache=json.loads(g.read(cache)) if cache.is_file() else {}
    records=json.loads(g.read(search/'exchange.json'))
    allps=set()
    code='''import Erdos302.Local
import Erdos302.LocalPrimes

namespace Erdos302.Exchange
open Local LocalPrimes

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

'''
    for w in records:
        n=w['n'];x=w['x'];y=w['y']
        F=[[x,y,n]];C=[n];X={x:w['xf'],y:w['yf']}
        for v,a,b,p,q in w['crowns']:
            C.append(v);F.append(sorted([v,a,b]));X.update({a:p,b:q})
        R='['+',\n  '.join(str(tuple(e)) for e in F)+']'
        code+=f'''namespace At{n}
private def C : Finset ℕ := {as_set(C)}
private def X : Finset ℕ := {as_set(X)}
private def rows : List Row := {R}

'''
        for i,(z,P) in enumerate(X.items()):
            allps.update(P)
            proof='⟨'+', '.join('cert'+str(p) for p in P)+', trivial⟩'
            method='decide +kernel' if full else 'native_decide'
            code+=f'''private theorem guard{i} : protectedAt {n} C {z} :=
  protect {P} {proof} (by decide +kernel) (by {method})

'''
        code+=f'''theorem flat : f {n} = f {n-1} := by
  refine flat_of_exchange rows C X (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  intro z hz
  simp only [X, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with '''+'|'.join('rfl' for _ in X)+'\n'
        for i in range(len(X)):code+=f'  · exact guard{i}\n'
        code+=f'\n#print axioms flat\nend At{n}\n\n'
    g.primes(lib/'LocalPrimes.lean','LocalPrimes',[[1,*sorted(allps)]])
    g.put(cache,json.dumps(g.cache,sort_keys=True,separators=(',',':'))+'\n')
    g.put(lib/'Exchange.lean',code+'end Erdos302.Exchange\n')
if __name__=='__main__':
    render(g.here,g.lib,'--check' in sys.argv)
