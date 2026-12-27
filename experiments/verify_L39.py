"""Exact checks for L39. Run with Python 3.10+ and assertions enabled.
No numerical linear algebra library is needed to check the supplied bases.
"""
import argparse
from itertools import product
from math import isqrt
from pathlib import Path
from fractions import Fraction as Q
import json

from bisect import bisect_left

if not __debug__:
    raise RuntimeError("Assertions required")
HERE=Path(__file__).resolve().parent
RANGES=[[5,13],[6,17],[8,24],[11,31],[13,38],[17,49],[21,59],[26,74],[31,89],[36,105],[40,120],[45,137],[49,152],[51,160],[53,170],[55,177],[57,184],[58,191],[61,196],[64,204]]
def synth(b):
    assert "11" not in b
    n=len(b)
    A=0
    for i,e in enumerate(b):
        A=27*A+16**i*int(e)
    m=16**n
    z=11*A*pow(27,-n,m)%m
    z+=m*((162-z)*pow(m,-1,297)%297)
    assert z%297==162 and z>0
    s=[z]
    for e in map(int,b):
        assert s[-1]%16==e
        s.append((27*s[-1]-11*e)//16)
    return s

STARTS=(
1284557936532994956953466670966361158878487293817699701635,
2110831866612831772262756314698988420700154193602552201216,
3485917616613875411635631022549693750845880246736466787971,
5266683654110399826254944235281179766427925330534139431824)
def gen(t):
    s=[27*t]
    b=''
    for k in range(56):
        e=s[-1]%16
        if e>1:break
        b+=str(e)
        s.append((27*s[-1]-11*e)//16)
    return s,b
def val(x,p):
    v=0
    while x%p==0:v+=1;x//=p
    return v
def imin(w,start):
    def rec(i,z):
        if i>=len(w):
            yield z
            return
        yield from rec(i+1,z)
        yield from rec(i+2,z+w[i])
    return rec(0,start)
def minS(m):
    # m edges; S=8+11*k (k>=14, i.e. S>=162)
    if m==0:return 162
    mod=16**m; mask=mod-1
    W=[(16**i*pow(27,-i-1,mod))&mask for i in range(m)]
    c=m//2
    left=sorted(z&mask for z in imin(W[:c+1],-162*pow(11,-1,mod)))
    left0=sorted(z&mask for z in imin(W[:c],-162*pow(11,-1,mod)))
    best=mod
    for l,r in ((left,imin(W[c+2:],0)),(left0,imin(W[c+3:],W[c+1]) if c+1<m else [])):
        for k in r:
            t=(-k)&mask
            i=bisect_left(l,t)
            v=(l[i] if i<len(l) else l[0]+mod)-t
            if v<best: best=v
    s=162+11*best
    v=s;s0=-1
    for i in range(m):
        e=v%16
        assert e<2 and e+s0<2
        v=(27*v-11*e)//16
        s0=e
    return s

def determinant(A):
    a=[list(row) for row in A]
    n=len(a)
    sign,prev=1,1
    for i in range(n-1):
        pivot=next(j for j in range(i,n) if a[j][i])
        if i!=pivot:
            a[i],a[pivot]=a[pivot],a[i]
            sign=-sign
        for j in range(i+1,n):
            for k in range(i+1,n):
                a[j][k],rem=divmod(a[j][k]*a[i][i]-a[j][i]*a[i][k],prev)
                assert rem==0
        prev=a[i][i]
    return a[-1][-1]*sign

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def search(C,B,bound):
    n=len(C)
    assert all(len(row)==n and all(type(k) is int for k in row) for row in C)
    assert abs(determinant(C))==1
    G=[[dot(v,u) for u in B] for v in B]
    den=1
    for k in range(n):
        v=G[k][k]
        assert v>0
        for i in range(k+1,n):
            for j in range(i,n):
                d=G[i][j]*v-G[k][i]*G[k][j]
                G[i][j],r=divmod(d,den)
                assert not r
        den=v
    ct=0
    leaves=0
    z=[0]*n
    def visit(i,budget):
        nonlocal ct, leaves
        ct+=1
        # Leading-minor scaled budget. No search cutoff.
        if i<0:
            leaves+=1
            if any(z):
                raise RuntimeError(("witness",max(abs(dot(z,col)) for col in zip(*C))))
            return
        p=G[i-1][i-1] if i else 1
        t=G[i][i]
        u=sum(G[i][j]*z[j] for j in range(i+1,n) if z[j])
        b=budget*p
        w=isqrt(b)
        for k in range(-((w+u)//t),(w-u)//t+1):
            z[i]=k
            left,r=divmod(b-(t*k+u)**2,t)
            assert r==0 and left>=0
            visit(i-1,left)
    visit(n-1,bound*den)
    assert leaves==1
    return ct,leaves

def embed(C,b):
    n=len(C)
    f=2**(b+1)//n; a=Q(27,16)
    h=2**b//(3*a**n)
    scale=128
    u=Q(27,43)
    T=2**b-u
    assert f*n*u/(2*T)+Q(n,2*scale) < 1
    assert h*(2*u*(a**n-1)/(T*(a-1))+n*u**2/T**2)+Q(n,2*scale)<1
    xs=[round(scale*f*a**i) for i in range(n)]
    ys=[round(scale*h*a**(2*i)) for i in range(n)]
    B=[[scale*x for x in row]+[512*scale*sum(row),dot(row,xs),dot(row,ys)] for row in C]
    return B

def windows(data):
    lo=4
    for n,b in RANGES:
        C=data["windows"][str(n)]
        assert len(C)==n
        smallest=minS(lo-1)
        assert smallest>=2**b
        nodes,leaves=search(C,embed(C,b),(26*128)**2*(n+2))
        print(lo,n,b,smallest,nodes,leaves,flush=True)
        lo=n+1
    assert lo==65

def samples(data):
    assert len(data["samples"])==len(STARTS)==4
    for t,C in zip(STARTS,data["samples"]):
        s,b=gen(t)
        assert t%11==6 and len(C)==len(s)==57 and "11" not in b
        B=[row+[dot(row,s),dot(row,[x*x for x in s])] for row in C]
        assert search(C,B,206**2*57)==(58,1)
    print("Four 57-state samples, coefficient bound 206: PASS")

def intervals(start,target,eps,allow_plus):
    a=Q(16,27)
    M=1/(1-a*a)
    live={(Q(0),allow_plus,0)}
    nodes=0
    for i in range(start,101):
        nxt=set()
        for x,pos,prev in live:
            nodes+=1
            for v in ([0] if prev else ([-1,0,1] if pos else [-1,0])):
                y=x+v*a**i
                up=pos and v>=0
                t=M*a**(i+1+int(v!=0))
                if y-t<=target+eps and y+(t if up else 0)>=target-eps:
                    nxt.add((y,up,v))
        if not nxt:return i,nodes
        live=nxt
    raise AssertionError("unresolved")

def construct(signs,old=False):
    # One period length for the old construction, H+2 for the new one.
    H=len(signs)
    L=H+2
    u,v=27**L,16**L
    pos={}
    b=""
    if old:
        for parity in (0,1):
            for sig in (-1,1):
                w="0"+"".join(str(int(x==sig and i%2==parity))
                               for i,x in enumerate(signs,1))+"0"
                if "1" not in w: continue
                h=[-u**3,u**3+u*v*v+v*u*u,-v**3-u*v*v-v*u*u,v**3]
                for k in range(4):
                    pos[len(b)+(k+1)*L]=h[k]*sig
                b+=6*w
    else:
        for j,sig in enumerate(signs,1):
            if not sig: continue
            a=L-1-j
            left=(a<=L-a)
            delta=min(a,L-a)
            # x is the active phase, y the auxiliary zero phase.
            x,y=(256**delta,-729**delta) if left else (-729**delta,256**delta)
            flip=-sig*(1 if x>0 else -1)
            for k,h in enumerate((u,-v,-u,v)):
                p=len(b)+(k+1)*L
                pos[p+a]=x*h*flip
                pos[p if left else p+L]=y*h*flip
            b+=6*("0"*(L-1)+"1")
    if not b:
        b="0"*max(6*L,12)
        if old:
            h=[-u**3,u**3+u*v*v+v*u*u,-v**3-u*v*v-v*u*u,v**3]
            pos={(k+1)*L:w for k,w in enumerate(h)}
        else:
            pos={i:w for i,w in enumerate((-19683,38259,-22672,4096))}
    return b,pos

def sign_test(signs,old):
    b,d=construct(signs,old)
    H=len(signs)
    s=synth(b)
    c={}
    for i,k in d.items():
        c[i]=c.get(i,0)-k
        c[i+1]=c.get(i+1,0)+k
    assert any(c.values()) and sum(c.values())==sum(d.values())==0
    assert max(c)+H<len(s)
    cap=max(map(abs,c.values()))
    if not old and any(signs):
        k=max(min(H+1-j,j+1) for j,x in enumerate(signs,1) if x)
        assert cap<=(729**k+256**k)*27**(H+2)
        if signs[:-1]==(0,)*(H-1):
            assert cap==985*27**(H+2)
    for j,tgt in enumerate((0,)+signs):
        assert not sum(z*s[i+j] for i,z in c.items())
        assert not sum(z*s[i+j]**2 for i,z in c.items())
        for p in (2,3):
            assert not sum(z*val(s[i+j],p) for i,z in c.items())
        hit=[(s[i+j],z) for i,z in d.items() if b[i+j]=="1" and z]
        if not tgt:
            assert not hit
            continue
        # Independent sign check via x <= -log(1-x) <= x/(1-x).
        lo=hi=Q(0)
        for X,k in hit:
            t=Q(11,27*X)
            a1,a2=-k*t,-k*t/(1-t)
            lo+=min(a1,a2)
            hi+=max(a1,a2)
        assert (lo>0 if tgt==1 else hi<0)
    return s[0]//27,cap,d

def audit(cert):
    a=Q(16,27)
    T=1-2*(a*a+a**4)
    assert intervals(6,T,Q(1,10**20),True)==(78,294)
    assert intervals(9,T-2*a**7,Q(1,10**8),False)==(25,17)
    print("L37 independent signed interval trees: PASS")
    # Sharp height for a uniform, non-splitting all-zero example.
    c=[x*y for x in (1,-1,-1,1) for y in (19683,-18576,4096)]
    assert max(map(abs,c))==19683 and sum(c)==0
    assert sum(i*x for i,x in enumerate(c))==0
    for r in (Q(27,16), Q(729,256)):
        assert not sum(x*r**i for i,x in enumerate(c))
    count=0
    for h in range(1,6):
        for signs in product((-1,0,1),repeat=h):
            sign_test(signs,False)
            sign_test(signs,True)
            count+=1
    print("Old and new signed patterns checked independently", count)
    print("H=1 example t, cap, d",sign_test((1,),False))
    for h in (6,10,20,50):
        sign_test((0,)*(h-1)+(1,),False)
    if cert:
        x=json.loads(cert.read_text(encoding="utf-8"))
        S=synth(x['word'])
        assert S[0]==27*int(x['t'])
        got=[]
        for line in x["rows"]:
            I=x["edges"]
            d=list(map(int,line["d"]))
            c=[0]*len(S)
            assert len(I)==len(d) and not sum(d)
            for i,z in zip(I,d):
                assert 16*S[i+1]==27*S[i]
                c[i]-=z
                c[i+1]+=z
            def moment(j,k):
                return sum(w*S[i+j]**k for i,w in enumerate(c) if w)
            assert moment(0,1)==moment(0,2)==0
            m=[moment(j,k) for j in (1,-1) for k in (1,2)]
            m+=[sum(w*val(S[i+j],p) for i,w in enumerate(c) if w)
                for j in (1,-1) for p in (2,3)]
            assert m==line["target"]
            got.append(m)
        A=[[0]*8 for _ in range(8)]
        for i,v in enumerate((352,1411344,297,1672704,4,3,4,3)):
            A[i][i]=v
        A[0][1]=1074304
        A[2][3]=1582713
        assert A==got
        print("L38 independent 8-generator check: PASS")
    else:
        print("Skipped old L38 JSON. Supply --l38 to repeat the 8-generator check.")

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--l38",type=Path)
    args=ap.parse_args()
    alternatives=[HERE/"L38_certificate.json",HERE.parent/"L38"/"L38_certificate.json"]
    cert=args.l38 or next((p for p in alternatives if p.is_file()),None)
    audit(cert)
    obj=json.loads((HERE/"L39_certificate.json").read_text(encoding="utf-8"))
    samples(obj)
    windows(obj)
    print("L39 PASS")
