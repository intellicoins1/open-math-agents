#!/usr/bin/env python3
"""Stdlib-only independent checker for T86PowerCertificates.json."""
import json,math,sys,hashlib,time,gzip
from pathlib import Path
start=time.monotonic();path=Path(sys.argv[1]);encoded=path.read_bytes();raw=gzip.decompress(encoded) if path.suffix=='.gz' else encoded;x=json.loads(raw);M=247371098958;assert x['limit']==M
# Every odd base and every odd exponent >=3; b=1 gives the centers 0,2.
centers={0,2};e=3
while 3**e<=M+1:
 b=3
 while b**e-1<M:
  a=b**e
  for delta in (-1,1):
   m=a+delta
   if 0<=m<M:centers.add(m)
  b+=2
 e+=2
bank={}
for p,a,fs in x['certificates']:
 assert isinstance(p,int) and p>1000 and p not in bank and 1<a<p
 assert fs and all(q>1 and exp>0 for q,exp in fs)
 assert len({q for q,exp in fs})==len(fs)
 assert math.prod(q**exp for q,exp in fs)==p-1
 bank[p]=(a,fs)
def smallprime(p):
 if p<2:return False
 return all(p%d for d in range(2,math.isqrt(p)+1))
proven=set();active=set()
def certify(p):
 if p in proven:return
 if p<=1000:assert smallprime(p);proven.add(p);return
 assert p in bank and p not in active
 active.add(p);a,fs=bank[p]
 for q,_ in fs:assert q<p;certify(q)
 assert pow(a,p-1,p)==1
 for q,_ in fs:assert math.gcd(pow(a,(p-1)//q,p)-1,p)==1
 active.remove(p);proven.add(p)
seen=set();witnessprimes=set();maxk=0
for m,k,sign in x['witness']:
 assert m in centers and m not in seen and 1<=k and sign in (-1,1)
 seen.add(m);p=m+2**k+sign;assert p>1;certify(p);witnessprimes.add(p);maxk=max(maxk,k)
missing=centers-seen
if '--allow-incomplete' in sys.argv:
 assert missing=={58818484368}
else:assert not missing
# Validate even unused certificate rows, so the entire file is independently checked.
for p in bank:certify(p)
print('PASS centers',len(centers),'witnessed',len(seen),'missing',sorted(missing),'witness_primes',len(witnessprimes),'certified_primes',len(proven),'lucas_nodes',len(bank),'max_k',maxk,'sha256',hashlib.sha256(raw).hexdigest(),'seconds',round(time.monotonic()-start,2))
