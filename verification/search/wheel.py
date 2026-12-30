"""Optional wheel for exploring disjoint arithmetic progressions in parallel."""
from pathlib import Path
from math import gcd
import sys
def wheel(a,d,ms,modulus):
    if d%modulus:raise ValueError('Choose a divisor of the progression modulus')
    out=[]
    for r in range(modulus):
        n=a+r*d
        if any(gcd(numer//m,modulus)>1 for numer,m in zip(range(n,n+len(ms)),ms)):continue
        out.append((r,n,d*modulus,ms))
    return out
if __name__=='__main__':
    a,d,*ms=map(int,Path(sys.argv[1]).read_text().split())
    W=int(sys.argv[2])
    with open(sys.argv[3],'w') as dest:
        for j,(r,m,b,seq) in enumerate(wheel(a,d,ms,W),1):
            print(m,b,*seq,file=dest)
            print(j,r,W)
