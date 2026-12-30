"""Recover the progression for the base profile in solution.json by CRT."""
import json
from math import gcd
from pathlib import Path
here=Path(__file__).resolve().parent
s=json.loads((here/'solution.json').read_text('utf-8'))
ms=[r[0] for r in s['rows']]
a,d=0,1
for j,m in enumerate(ms):
    g=gcd(m,d)
    if (a+j)%g:raise ValueError('incompatible congruence')
    r=m//g
    a+=d*((-(a+j)//g*pow(d//g,-1,r))%r)
    d*=r
t,rem=divmod(s['start']+1-a,d)
if rem:raise ValueError('wrong progression')
print('First integer N =',a,'+',d,'* t')
print('t =',t)
(here/'progression.txt').write_bytes((' '.join(map(str,[a,d,*ms]))+'\n').encode('ascii'))
