import sys,json,math,collections
from flint import fmpz
bound=int(sys.argv[1]);bulk=int(sys.argv[2]);limit=int(sys.argv[3])
sieve=bytearray(b'\x01')*(bound+2**bulk+1);sieve[:2]=b'\x00\x00'
for f in range(2,math.isqrt(len(sieve)-1)+1):
 if sieve[f]:sieve[f*f::f]=bytes(1+(len(sieve)-1-f*f)//f)
hist=collections.Counter();extra=[];miss=[]
for m in range(0,bound,2):
 k=next((e for e in range(1,bulk+1) if sieve[m+(1<<e)-1] or sieve[m+(1<<e)+1]),None)
 if k is None:
  for e in range(bulk+1,limit+1):
   for sign in (-1,1):
    p=m+(1<<e)+sign
    if fmpz(p).is_prime():
     k=e;extra.append([m,e,sign]);break
   if k:break
 if k:hist[k]+=1
 else:miss.append(m)
print(json.dumps(dict(bound=bound,bulk=bulk,limit=limit,low_shifts='1..bulk inclusive; even m in [0,bound)',exceptions=extra,unresolved=miss,histogram=hist)))
