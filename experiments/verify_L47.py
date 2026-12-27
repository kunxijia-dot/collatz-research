"""L47. Run python -B verify_L47.py. Only standard library, no -O."""
assert __debug__
from math import gcd
from functools import lru_cache
from itertools import product
from collections import Counter
D=(4,6,9)
W=tuple(map(int,'494996646466469994644'))
def C(w,c):
 return sum((x-c)*27**(len(w)-1-i)*16**i for i,x in enumerate(w))
A=C(W,6)

E=sorted(set(zip((6,)+W,W+(6,)))|{(6,6),(4,4)})
def rows():
 for vals in product(D,repeat=len(E)):
  f=dict(zip(E,vals));c=f[6,6];h=f[4,4]-f[4,6]-f[6,4]+c
  B=16*C([f[a,b] for a,b in zip(W,W[1:]+(6,))],c)+27**21*(f[6,4]-c)
  yield ''.join(map(str,vals)),c,h,B
from fractions import Fraction as F
x=F(16,27)
L=1/x**21
t=1/L
R=[]
for s,c,h,B in rows():
 if h:
  a,b=sorted([F(-B,h*16**21),F(16*A-B,h*16**21)])
  R.append((a,b,s,h,B))
from bisect import bisect_left,bisect_right
R.sort()
aa=[r[0] for r in R]
U=max(b-a for a,b,*_ in R)
def hit(l,r):
 return [(s,h) for a,b,s,h,B in R[bisect_left(aa,l-U):bisect_right(aa,r)] if a<=r and b>=l]
def rough(j,k,N=50):
    b=x**k; a=b if k<N else 0
    denlo=1-b/(1-t)
    denhi=1/(1-t)-a
    for p,q in product((0,1),repeat=2):
        lo=j*L+p-b*q-b*t/(1-t)
        hi=j*L+p-a*q+t/(1-t)
        yield p,q,min(lo/denlo,lo/denhi),max(hi/denlo,hi/denhi)
def fine(j,k,p,q):
 v=x**k
 for l,r in ([(t,t/(1-t))] if p==1 else [(t*x,t*x/(1-t)),(0,t*x*x/(1-t))]):
    dlow=1+l-v/(1-t)
    dhigh=1+r-v
    lo=j*L+p-v*q-v*t/(1-t)
    hi=j*L+p-v*q+t/(1-t)
    yield min(lo/dlow,lo/dhigh),max(hi/dlow,hi/dhigh)

def intervals():
 eps=F(1,10**6)
 assert len(R)==16038
 assert all(not 0<B<16*A for s,c,h,B in rows() if h==0)
 assert 1-x/(1-t)>F(2,5) and t*F(2,5)*eps/27>F(1,10**13)
 seen=set(); accepted=[]
 for j,k in product(range(2),range(1,51)):
    for p,q,l,r in rough(j,k):
        # closed intersections, including a margin in the tau coordinate
        for rule,hh in hit(l-eps,r+eps):
            seen.add((j,k,p,q,rule))
            assert k<50
            for ll,rr in fine(j,k,p,q):
                if (rule,hh) in hit(ll-eps,rr+eps):
                    accepted.append((j,k,p,q,rule))
                    lo,hi=sorted(F(B0+hh*16**21*y,16*A) for y in (ll,rr))
                    assert F(3785,10000)<lo<=hi<F(3788,10000)
                    print("exact theta bounds",lo,hi)
 assert accepted==[(0,4,1,0,S)]
 print("rough",len(seen),len(set(v[-1] for v in seen)),"fine",accepted)

def gauss(u,m,H):
 # Shortest vector of {(a,b): b=16v, a=u*v mod m}.
 a,b=u,16
 c,d=m,0
 while True:
    n=a*a+b*b
    if c*c+d*d<n:
        a,b,c,d=c,d,a,b
        continue
    dot=a*c+b*d
    if 2*abs(dot)<=n:break
    q=(2*dot+n)//(2*n)
    c-=q*a
    d-=q*b
 if b<0:a,b=-a,-b
 if 0<a<b<=H and a%2 and b%32==16 and gcd(a,b)==1:
    return (a,b)
 return None

@lru_cache(None)
def both(u,m,H):
 g=gauss(u,m,H)
 assert g==recon(u,m,H)
 return g

S='499466644'
f=dict(zip(E,map(int,S)))
B0=16*C([f[a,b] for a,b in zip(W,W[1:]+(6,))],6)-2*27**21
assert B0==68237498287665497031503322
h=-3
def patterns(s,kind):
 def it(pre,lo):
    for flag in (0,1) if pre[-1]+21>=s else (0,):
        yield pre,flag
    for j in range(lo,s):
        yield from it(pre+(j,),j+21)
 yield from it((0,21),42) if kind==0 else it((4,),26)
def recon(u,M,H):
    x0,x1=M,u
    b0,b1=0,1
    while x1>=H:
        q,x2=divmod(x0,x1)
        x0,x1=x1,x2
        b0,b1=b1,b0-q*b1
    if not 0<x1<16*b1<=H or b1%2==0 or x1%2==0 or (x1-u*b1)%M:return None
    return (x1,16*b1)
def mods(s,kind):
 mod=16**s
 x=16*pow(27,-1,mod)%mod
 X=[pow(x,i,mod) for i in range(s)]
 for pos,flag in patterns(s,kind):
    U=sum(X[i] for i in pos)%mod
    V=(sum(X[i] for i,j in zip(pos,pos[1:])if j==i+21)+flag*X[pos[-1]])%mod
    yield U,V,pos,flag
def word(pos,s):
 w=[6]*(s+1)
 for i in pos:
    w[i+1:i+22]=W
 return tuple(w[:s+1])
def testH(a,b,pos,s):
 d=word(pos,s)
 e=[f[i,j] for i,j in zip(d,d[1:])]
 m=16**s
 T=(a*C(d[:s],0)-b*C(e,0))*pow(27,-s,m)%m
 if T>m//2:T-=m
 return abs(T)<b,T
def sieve(s,bits):
 from collections import Counter
 sq=16**s
 M=sq*2**83
 H=1<<bits
 assert M>2*H*H//16 and sq>2*H
 ua=pow(A//2,-1,M)
 c=(B0//2*ua)%M
 d=h*ua%sq
 R1=list(mods(s,0));R2=list(mods(s,1))
 print(s,bits,len(R1),len(R2),len(R1)*len(R2),flush=True)
 seen=set(); good=Counter();Y=set()
 for u,v,p,g in R1:
    for uu,vv,q,j in R2:
        tau=(v-vv)*pow(u-uu,-1,sq)%sq
        
        seen.add(tau)
        ab=both((c+((tau*d)<<83))%M,M,H)
        if ab is None:continue
        good['recon']+=1
        a,b=ab
        if not 3785*b<10000*a<3788*b:continue
        good['interval']+=1
        Y.add(ab)
        ok,T=testH(a,b,p,s)
        assert T==testH(a,b,q,s)[1]
        # Reconstruct residues by undoing 70 steps instead of computing C.
        digits=word(p,s)
        pairs=[f[i,j] for i,j in zip(digits,digits[1:])]
        y=z=0
        inv=pow(27,-1,sq)
        for i in reversed(range(s)):
            y=(16*y-digits[i])*inv%sq
            z=(16*z-pairs[i])*inv%sq
        assert (b*z-a*y-T)%sq==0
        if ok:
            good['H']+=1
            print('survivor',a,b,p,q,flush=True)
 print(len(seen),good,'samples',sorted(Y,key=lambda i:i[1])[:2],flush=True)

 assert (len(R1),len(R2),len(seen))==(106,623,17794)
 assert (good['recon'],good['interval'],len(Y),good['H'])==(2021,329,13,0)

def check_real_only():
 # Two distinct paths with coincident real projection, without the
 # integer-intercept requirement. Both tiles occupy 43 places.
 tau=1/(1+t-x**4)
 theta=(B0+h*16**21*tau)/(16*A)
 assert F(3785,10000)<theta<F(3788,10000)
 a,b=theta.numerator,theta.denominator
 tile1=(6,)+W+W
 tile2=(6,)*5+W+(6,)*17
 def constant(tile):
    out=[f[i,j] for i,j in zip(tile,tile[1:]+(6,))]
    return a*C(tile,0)-b*C(out,0)
 assert constant(tile1)==constant(tile2)
 H0=F(constant(tile1),27**43-16**43)
 assert H0.denominator!=1
 print("two tiles: nonintegral intercept, denominator",H0.denominator)

if __name__=="__main__":
 intervals()
 sieve(70,182)
 check_real_only()
 print("All finite checks passed.")
