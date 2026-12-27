"""L38. Exact certificates for the shift laws. Python 3.10+, standard library.
Run without -O. Optional --export writes a fresh JSON certificate.
"""
import argparse
import json
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions.")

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
def joint(s,b):
    J=[i for i,e in enumerate(b) if e=='1']
    I=[i for i in range(J[0]+2,J[-1]-1) if b[i]=='0']
    cols=[]
    for i in I:
        col=[1,s[i],s[i]**2]
        for j in [1,-1]:
            col += [s[i+1+j]**k-s[i+j]**k for k in (1,2)]
        for j in [1,-1]:
            col+=[val(s[i+1+j],p)-val(s[i+j],p) for p in [2,3]]
        cols.append(col)
    return cols,I

def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))


def reduce_columns(cols,n):
    """Triangularize first n coordinates using integral column operations."""
    C=[v.copy() for v in cols]
    assert len(C)>=n
    for i in range(n):
        assert any(v[i] for v in C[i:])
        for j in range(i+1,len(C)):
            while C[j][i]:
                k=C[i][i]//C[j][i]
                C[i],C[j]=C[j],[x-k*y for x,y in zip(C[i],C[j])]
        if C[i][i]<0:
            C[i]=[-v for v in C[i]]
        for j in range(i):
            k=C[j][i]//C[i][i]
            if k:
                C[j]=[x-k*y for x,y in zip(C[j],C[i])]
    return C


# A+, B+, A-, B-, v2+, v3+, v2-, v3-, one generator per row.
TARGET=[
    [352,1074304,0,0,0,0,0,0],
    [0,1411344,0,0,0,0,0,0],
    [0,0,297,1582713,0,0,0,0],
    [0,0,0,1672704,0,0,0,0],
    [0,0,0,0,4,0,0,0],
    [0,0,0,0,0,3,0,0],
    [0,0,0,0,0,0,4,0],
    [0,0,0,0,0,0,0,3]
]


def solve(C,track):
    n=len(C)
    perm=[0,7,8,9,10,3,5,1,2,4,6]
    X=reduce_columns([[v[j] for j in perm]+
                      ([int(i==h) for h in range(n)] if track else [])
                      for i,v in enumerate(C)],11)
    X=reduce_columns([[v[perm.index(j)] for j in range(11)]+v[11:] for v in X],11)
    return ([v[3:11] for v in X[3:11]], [v[11:] for v in X[3:11]],
            [v[11:] for v in X[11:]])


def shorten(K,U):
    """Use two kernel vectors to reduce sizes. Correctness checked below."""
    a,b=K
    while True:
        if dot(a,a)>dot(b,b):
            a,b=b,a
        k=(dot(a,b)*2+dot(a,a))//(2*dot(a,a))
        if k==0:
            break
        b=[x-k*y for x,y in zip(b,a)]
    out=[]
    for v in U:
        while True:
            old=dot(v,v)
            for row in (b,a):
                k=(dot(row,v)*2+dot(row,row))//(2*dot(row,row))
                v=[x-k*y for x,y in zip(v,row)]
            if dot(v,v)==old:
                break
        out.append(v)
    return out


def weights(s,I,d):
    c=[0]*len(s)
    for i,v in zip(I,d,strict=True):
        c[i]-=v
        c[i+1]+=v
    assert sum(c)==0
    return c


def actual(s,c,j):
    """Direct evaluation at the shifted positions, without column formulas."""
    items=[(v,s[i+j]) for i,v in enumerate(c) if v]
    assert all(0<=i+j<len(s) for i,v in enumerate(c) if v)
    return [sum(v*x**k for v,x in items) for k in (1,2)]+[
            sum(v*val(x,p) for v,x in items) for p in (2,3)]


def residues(row):
    a,b,g,h,x,y,z,t=row
    assert a%352==g%297==x%4==y%3==z%4==t%3==0
    assert (b-1074304*(a//352))%1411344==0
    assert (h-1582713*(g//297))%1672704==0


def constants():
    r,l=45009,75952
    assert (r%11,r%27,r%256)==(8,0,209)
    assert (l%11,l%16,(16*l+11)%729)==(8,0,0)
    assert 27*209%256==11
    # D+ = -512, D- = 729 in the two generators with nonzero sum.
    bp=(-594*r+121)*(-512)//256
    bm=(352*l+121)
    assert bp==53470450 and bm==26735225
    assert bp%176418==1074304%176418 and 1074304%16==0
    assert bm%61952==1582713%61952 and 1582713%27==0
    from math import lcm
    assert lcm(176418,16)==1411344 and lcm(61952,27)==1672704
    for x in range(512):
        if x%16==0:
            assert x*(x-16)%512==0
        if x%256==209:
            assert (x*(x-16)-209*(209-16))%512==0
    for x in range(729):
        if x%27==0:
            assert x*x%729==0
        if (16*x+11)%729==0:
            assert (x*x-l*l)%729==0
    beta=Q(11,27)
    B=Q(27,43)
    assert 26*(B+beta)/(1-(B+beta)/162)/(1-Q(16,27))<100
    assert 1-B/162>Q(1,2)


def certificate():
    b="10010010001000001010010"
    s=synth(b)
    assert s[0]//27==43603917623123376954315903875
    C,I=joint(s,b)
    assert I==[2,4,5,7,8,9,11,12,13,14,15,17,19]
    H,U,K=solve(C,True)
    assert H==TARGET
    V=shorten(K,U)
    for d,row in zip(V,TARGET,strict=True):
        assert [dot(d,col) for col in zip(*C)]==[0,0,0]+row
        assert sum(d)==0 and all(16*s[i+1]==27*s[i] for i in I)
        c=weights(s,I,d)
        assert actual(s,c,0)==[0]*4
        a=actual(s,c,1)
        g=actual(s,c,-1)
        assert a[:2]+g[:2]+a[2:]+g[2:]==row
        assert sum(c[i]*(s[i]%16) for i in range(len(s)-1))==-512*(a[0]//352)
        assert sum(c[i]*(s[i-1]%16) for i in range(1,len(s)))==729*(g[0]//297)
        residues(row)
    print("8 generators verified independently on", b)
    print("Largest absolute edge coefficient has",len(str(max(abs(x) for v in V for x in v))),"digits.")
    assert max(abs(x) for d in V for x in weights(s,I,d))<10**87
    return dict(t=str(s[0]//27),word=b,edges=I,
                columns=["A+","B+","A-","B-","v2+","v3+","v2-","v3-"],
                rows=[dict(target=r,d=list(map(str,d))) for r,d in zip(TARGET,V)])


def samples():
    for n,t in enumerate(STARTS,1):
        s,b=gen(t)
        assert len(b)==56 and "11" not in b and t%11==6 and s[-1]%16>1
        C,I=joint(s,b)
        H,_,_=solve(C,False)
        for row in H:
            residues(row)
        assert (H==TARGET)==(n!=1)
        index=prod(a[i]//r[i] for i,(a,r) in enumerate(zip(H,TARGET)))
        print("Sample",n,"edges",len(I),"index",index)

def block(word):
    L=len(word)
    u,v=27**L,16**L
    # Coefficients of (X-1)(vX-u)(v^2 X-u^2).
    d=[-u**3,u**3+u*v*v+v*u*u,-v**3-u*v*v-v*u*u,v**3]
    for x in [Q(1),Q(u,v),Q(u*u,v*v)]:
        assert sum(k*x**i for i,k in enumerate(d))==0
    return d


def pattern(signs):
    blocks=[]
    for parity in (0,1):
        for sigma in (-1,1):
            word="0"+"".join(str(int(x==sigma and i%2==parity))
                             for i,x in enumerate(signs,1))+"0"
            if "1" in word:
                blocks.append((word,sigma))
    if not blocks:
        blocks=[("0"*(len(signs)+2),1)]
    b=""
    d=[]
    I=[]
    for word,sigma in blocks:
        I.extend(len(b)+len(word)*k for k in range(1,5))
        d.extend(sigma*v for v in block(word))
        b+=word*6
    s=synth(b)
    c=weights(s,I,d)
    assert any(c) and sum(d)==0
    for j,res in enumerate((0,)+signs):
        assert actual(s,c,j)==[0,0,0,0]
        seen=[]
        for m,(word,sigma) in enumerate(blocks):
            ids=I[4*m:4*m+4]
            z=[s[i+j] for i in ids]
            v=d[4*m:4*m+4]
            assert all(dot(v,[x**k for x in z])==0 for k in (0,1,2))
            assert all(int(b[i+j])==int(word[j]) for i in ids)
            assert v[3]*sigma>0 and z==sorted(set(z))
            if word[j]=="1":
                seen.append(sigma)
        # This checks the assumptions for the divided-difference sign proof.
        assert seen==([res] if res else [])


def patterns():
    b="01"*6
    s=synth(b)
    d=block("01")
    I=[2,4,6,8]
    assert s[0]==27*1571508009507728
    assert d==[-387420489,571245129,-200601856,16777216]
    c=weights(s,I,d)
    mods=[]
    for j in (0,1,2):
        assert actual(s,c,j)==[0]*4
        mods.append(prod(pow(s[i+j],k,5) for i,k in enumerate(c) if k)%5)
    assert mods==[1,4,1]
    print("12-bit example, ratios mod 5:",mods)
    count=0
    for h in range(1,6):
        for signs in product((-1,0,1),repeat=h):
            pattern(signs)
            count+=1
    print("Finite sign-pattern checks",count)


def bounded():
    # Direct check of the leading-term test, using exact rational products.
    # The examples test the shift formula only. They need not be L37 collisions.
    cases=0
    for t in STARTS:
        s,b=gen(t)
        for j in range(0,24):
            for length in (2,5,11,23,32):
                if s[j]<=100*27**(length-1):
                    continue
                d=[(i*13+3*j)%27-13 for i in range(length-1)]+[0]
                d[-1]=-sum(d)
                if abs(d[-1])>26:
                    d=[1]+[0]*(length-2)+[-1]
                assert sum(d)==0 and max(map(abs,d))<=26
                hit=any(x and b[j+i]=="1" for i,x in enumerate(d))
                alpha=sum(x*int(b[j+i])*Q(16,27)**i for i,x in enumerate(d))
                R=prod(Q(s[j+i+1],s[j+i])**x for i,x in enumerate(d))
                assert (R==1)==(not hit)==(alpha==0)
                assert (R>1)-(R<1)==(alpha<0)-(alpha>0)
                assert s[j]>200*27**(length-1)
                # Bound -log(1-x) between x and x+x^2/(1-x).
                lo=hi=Q(0)
                for i,k in enumerate(d):
                    if b[j+i]=="0" or not k:
                        continue
                    x=Q(11,27*s[j+i])
                    lo+=min(k*x,k*x/(1-x))
                    hi+=max(k*x,k*x/(1-x))
                scale=Q(27**length*s[j],11)
                code=round(scale*lo)
                assert code==round(scale*hi)==alpha*27**(length-1)
                for i in reversed(range(length)):
                    bit=0 if code%27==0 else 1
                    assert bit==int(bool(d[i]) and b[j+i]=="1")
                    code,rem=divmod(code-d[i]*bit*16**i,27)
                    assert rem==0
                assert code==0
                cases+=1
    print("Bounded transfer sign checks",cases)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--export",action="store_true")
    args=ap.parse_args()
    constants()
    result=certificate()
    samples()
    patterns()
    bounded()
    if args.export:
        with Path(__file__).with_name("L38_certificate.json").open(
                "x",encoding="utf-8") as fp:
            json.dump(result,fp,indent=2)
            fp.write("\n")
    print("PASS")
