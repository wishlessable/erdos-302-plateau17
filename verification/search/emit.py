"""Render the numeric Lean modules from the supplied finite data.

From the project root run python search/emit.py --check to reproduce
all numeric modules byte for byte. Pass --refactor to reconstruct the
Lucas inputs with GNU factor, or set FACTOR to its absolute path.
No solver, prime cache or output of this file is an axiom of the proof.
"""
from collections import Counter
from pathlib import Path
from math import gcd,prod
import argparse, os, json, subprocess

here=Path(__file__).resolve().parent
root=here.parent
lib=root/'Erdos302'
data=root/'formal/runs'
def read(p):return p.read_text(encoding='utf-8')
def check(ok,msg):
    if not ok:raise ValueError(msg)
def put(p,s):
    payload=s.encode('utf-8')
    if args.check:
        check(p.read_bytes()==payload,'mismatch '+str(p))
    else:p.write_bytes(payload)

def certificate(p):
    if p==2:return
    if str(p) in cache:return
    if p<3 or p%2==0:raise ValueError(p)
    cmd=os.environ.get('FACTOR','factor')
    if cmd=='flint':
        from flint import fmpz
        q=sorted(int(x) for x,r in fmpz(p-1).factor() for _ in range(r))
    else:
        q=sorted(map(int,subprocess.check_output([cmd,str(p-1)],text=True).split()[1:]))
    check(prod(q)==p-1 and min(q)>=2,'p-1')
    for x in set(q):certificate(x)
    for a in range(2,min(p,5000)):
        if pow(a,p-1,p)!=1:raise ValueError(f'composite {p}')
        if all(gcd(pow(a,(p-1)//x,p)-1,p)==1 for x in set(q)):
            cache[str(p)]=[a,q]
            return
    raise RuntimeError('no witness '+str(p))

def trace(a,e,p):
    rs=[]
    while e:
        e//=2;rs.append(str(pow(a,e,p)))
    return '['+','.join(rs)+']'

def primes(path,name,rows):
    needed=sorted({p for _,*P in rows for p in P})
    code=[read(here/'lucas.in').replace('Runs10',name)]
    if 2 in needed:code[0]=code[0].replace('private theorem cert2 :','theorem cert2 :')
    seen={2}
    def emit(p):
        if p in seen:return
        certificate(p)
        a,q=cache[str(p)]
        check(prod(q)==p-1 and min(q)>1,'lucas factors')
        for x in sorted(set(q)):emit(x)
        seen.add(p)
        prefix='' if p in needed else 'private '
        code.append(f'{prefix}theorem cert{p} : Nat.Prime {p} :=\n  step {p} {a} {trace(a,p-1,p)} (by decide +kernel)\n')
        parts=[]
        for x,r in sorted(Counter(q).items()):
            e=(p-1)//x
            t=f'(leaf {p} {a} {x} {pow(a,e,p)} {trace(a,e,p)} cert{x} (by decide +kernel) (by decide +kernel))'
            parts.append(t if r==1 else f'(many {r} {t})')
        node=parts.pop()
        while parts:node='(join '+parts.pop()+'\n    '+node+')'
        code.append('    '+node+' (by decide +kernel)\n\n')
    for p in needed:emit(p)
    for p in needed:code.append(f'#print axioms cert{p}\n')
    code.append(f'\nend Erdos302.{name}\n')
    put(path,''.join(code))
    print(name,len(needed),'target primes,',len(seen),'including dependencies')

def chain(row,method,t):
    m,*ps=row
    for p in ps:
        check(p>2*m,'insufficient separation')
        t=f'({method} (m := {m}) (by decide) cert{p} (by decide) {t})'
        m*=p
    return m,t

def gap_needed(row):
    m,*ps=row
    for p in ps:
        if p<=2*m:return True
        m*=p
    return False

def spread(row):
    m,*ps=row
    ds={1}
    for p in ps:ds.update([x*p for x in ds])
    ds=sorted(ds)
    check(all(2*m*x<=y for x,y in zip(ds,ds[1:])),'divisor spacing')
    k=prod(ps)
    cert='⟨'+', '.join(f'cert{p}' for p in ps)+', trivial⟩'
    return m*k,f'''by
    have sep : Separated (2*{m}) {k} :=
      spacing_of_list {ps} {cert}
        (by decide +kernel) (by decide +kernel)
    exact spread_flat (m := {m}) (s := {k}) (by decide) (by decide) sep flat{m}'''

def render():
    s=json.loads(read(here/'solution.json'))
    A=s['start'];rows=s['rows'];k=len(rows);bounds=s['neighbors']
    primes(lib/f'RunsPrimes{k}.lean',f'Runs{k}',rows)
    primes(lib/f'EndpointPrimes{k}.lean',f'Endpoints{k}',[row for row in bounds if row])
    put(here/'lucas.json',json.dumps(cache,sort_keys=True,separators=(',',':'))+'\n')
    code='import Erdos302.FileProof\nimport Erdos302.ExtendFamily\n'
    cases=set()
    if (here/'exchange.json').is_file():
        import importlib.util
        spec=importlib.util.spec_from_file_location('witness_lean',here/'witness_lean.py')
        mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
        mod.render(here,lib,args.check)
        cases={v['n'] for v in json.loads(read(here/'exchange.json'))}
        code+='import Erdos302.Exchange\n'
    if any(r[0]==2183 for r in rows):
        code+='import Erdos302.Base2183\n'
    if any(r[0]==2747 for r in rows):
        code+='import Erdos302.Base2747\n'
    code+=f'\nnamespace Erdos302.Runs{k}\n'
    for m in sorted({row[0] for row in rows}):
        if m==2747:
            code+='\nlemma flat2747 : f 2747 = f 2746 := Bound2747.flat\n\n#print axioms flat2747\n'
            continue
        if m==2183:
            code+='\nlemma flat2183 : f 2183 = f 2182 := Bound2183.flat\n\n#print axioms flat2183\n'
            continue
        if m in cases:
            code+=f'\nlemma flat{m} : f {m} = f {m-1} := Exchange.At{m}.flat\n\n#print axioms flat{m}\n'
            continue
        c=len(json.loads(read(data/f'b{m}.json')))
        code+=f'''
theorem flat{m} : f {m} = f {m-1} := by
  have upr : FileProof.testUpper {m} {c}
      (include_str ".."/"formal"/"runs"/"b{m}-projection.txt")
      (include_str ".."/"formal"/"runs"/"b{m}-proof.txt") = true := by native_decide
  have lwr : FileProof.testLower {m-1} {m-1-c}
      (include_str ".."/"formal"/"runs"/"b{m}.json") = true := by native_decide
  have h := FileProof.upper_sound upr
  have g := FileProof.lower_sound lwr
  exact le_antisymm (by omega) (Scale.monotone_step {m})

#print axioms flat{m}
'''
    put(lib/f'RunsBases{k}.lean',code+f'\nend Erdos302.Runs{k}\n')
    code=f'''import Erdos302.RunsPrimes{k}
import Erdos302.RunsBases{k}

namespace Erdos302.Runs{k}
open Scale

private theorem transfer_flat {{m p : ℕ}} (hm : 0 < m) (hp : Nat.Prime p)
    (big : 2*m ≤ p) (eq : f m = f (m-1)) : f (m*p) = f (m*p-1) := by
  have h := scale_delta hm hp.pos (separated_prime hp big)
  exact le_antisymm (by omega) (monotone_step _)
'''
    if any(map(gap_needed,rows)):
        code='import Erdos302.Divisors\n'+code+'''
private theorem spread_flat {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (gap : Separated (2*m) s) (eq : f m = f (m-1)) : f (m*s) = f (m*s-1) := by
  have h := scale_delta hm hs gap
  exact le_antisymm (by omega) (monotone_step _)
'''
    for j,row in enumerate(rows):
        if gap_needed(row):y,t=spread(row)
        else:y,t=chain(row,'transfer_flat','flat'+str(row[0]))
        check(y==A+j+1,'wrong target')
        code+=f'\ntheorem step{j} : f {y} = f {y-1} :=\n  {t}\n'
    code+=f'\ntheorem plateau{k} : f {A} = f {A+k} := by\n  rw ['+', '.join(f'step{i}' for i in reversed(range(k)))+']\n\n'
    put(lib/f'Runs{k}.lean',code+f'#print axioms plateau{k}\nend Erdos302.Runs{k}\n')
    code='import Erdos302.Divisors\n'+read(here/'endpoints.in').replace('KK',str(k))
    for m in sorted({row[0] for row in bounds if row}):
        check(0<m<=5,'growth')
        code+=f'''private theorem grow{m} : f {m} = f {m-1} + 1 := by
  have h := witness_sound (N := {m}) (D := []) (by decide +kernel)
  have sz : (survivors {m} []).toFinset.card = {m} := by decide +kernel
  have := size_bound {m-1}
  have upper : f {m} ≤ f {m-1} + 1 := atMostOne {m}
  omega

'''
    code+='''private theorem grow {m p : ℕ} (hm : 0 < m) (hp : Nat.Prime p)
    (big : 2*m ≤ p) (step : f m = f (m-1)+1) : f (m*p) = f (m*p-1)+1 :=
  transfer_growth hm hp.pos step (separated_prime hp big)

'''
    for row,target,side in zip(bounds,[A,A+k+1],['left','right']):
        if row is None:continue
        if row[0]==1:
            ps=row[1:]
            ds={1}
            for p in ps:ds.update([v*p for v in ds])
            ds=sorted(ds)
            check(all(2*x<=y for x,y in zip(ds,ds[1:])),'divisor gap')
            y=prod(ps)
            pr='⟨'+', '.join(f'cert{p}' for p in ps)+', trivial⟩'
            t=f'''by
    have sep : Separated 2 {y} :=
      spacing_of_list {ps} {pr}
        (by decide +kernel) (by decide +kernel)
    exact transfer_growth (m := 1) (s := {y}) (by decide) (by decide) grow1 sep'''
        else:
            y,t=chain(row,'grow','grow'+str(row[0]))
        check(y==target,'wrong boundary')
        code+=f'theorem {side}_growth : f {y} = f {y-1} + 1 :=\n  {t}\n\n'
    if not all(bounds):
        code+=f'''/-- A certified interval of constant values. No maximality is assumed. -/
theorem inside_plateau (j : ℕ) (hj : j ≤ {k}) :
    f ({A} + j) = f {A} := by
  have lo := increasing (a := {A}) (b := {A} + j) (by omega)
  have hi := increasing (a := {A} + j) (b := {A+k}) (by omega)
  exact le_antisymm (hi.trans_eq Runs{k}.plateau{k}.symm) lo

'''
        for side,row in zip(['left','right'],bounds):
            if row:code+=f'#print axioms {side}_growth\n'
        code+=f'#print axioms inside_plateau\nend Erdos302.Endpoints{k}\n'
        put(lib/f'Interval{k}.lean',code)
        code=read(here/'rational.in').replace('KK',str(k)).replace('BASE',str(A))
        code=code.replace(f'import Erdos302.Exact{k}',f'import Erdos302.Interval{k}')
        code=code.replace('exact_plateau.2.1 j hj','inside_plateau j hj')
        put(root/'Erdos302.lean',code)
        return
    code+=f'''/-- Both adjacent increments are one, and every step inside is flat. -/
theorem exact_plateau :
    f {A} = f {A-1} + 1 ∧
    (∀ j : ℕ, j ≤ {k} → f ({A} + j) = f {A}) ∧
    f {A+k+1} = f {A+k} + 1 := by
  refine ⟨left_growth, ?_, right_growth⟩
  intro j hj
  have lo := increasing (a := {A}) (b := {A} + j) (by omega)
  have hi := increasing (a := {A} + j) (b := {A+k}) (by omega)
  exact le_antisymm (hi.trans_eq Runs{k}.plateau{k}.symm) lo

#print axioms left_growth
#print axioms right_growth
#print axioms exact_plateau
end Erdos302.Endpoints{k}
'''
    put(lib/f'Exact{k}.lean',code)
    code=read(here/'rational.in').replace('KK',str(k)).replace('BASE',str(A))
    put(root/'Erdos302.lean',code)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--check',action='store_true')
    cli.add_argument('--refactor',action='store_true')
    args=cli.parse_args()
    cf=here/'lucas.json'
    cache={} if args.refactor or not cf.is_file() else json.loads(read(cf))
    render()
