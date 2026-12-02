import re,glob,math
from fractions import Fraction as F
cells=[]
for f in sorted(glob.glob('/home/user/goldbach-below-two/lean/GoldbachBelowTwo/Certificates/AllEvenCells/Data*.lean')):
    for line in open(f):
        line=line.strip()
        if line.startswith('⟨'):
            parts=re.findall(r'\(([^()]*)\)|(true|false)',line)
            vals=[p[0] or p[1] for p in parts]
            cells.append(vals)
print(len(cells))
ts={}
for c in cells:
    t=F(c[2]); v=F(c[3]); ts.setdefault(t,[]).append(v)
print(len(ts), float(max(ts)), float(min(ts)))
# primes
N=int(math.exp(float(max(ts))))+100
sieve=bytearray([1])*(N+1); sieve[0]=sieve[1]=0
for i in range(2,int(N**.5)+1):
    if sieve[i]: sieve[i*i::i]=bytearray(len(sieve[i*i::i]))
for t in sorted(ts):
    z=math.exp(float(t)); M=int(z)
    v=1.0
    for l in range(3,M+1):
        if sieve[l]: v*=(l-2)/(l-1)
    # next prime after M
    nxt=M+1
    while not sieve[nxt]: nxt+=1
    print(float(t), M, nxt, z-M, max(ts[t]), v, v-float(max(ts[t])))
