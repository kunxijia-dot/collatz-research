"""Read the two full-search transcripts. Python >=3.9, no dependencies.
This independently checks the listed witnesses, not the exhaustiveness of the search.
"""
from itertools import product
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use normal Python without -O")

blocks={(1,1,2):"P",(1,2,1):"Q",(2,1,1):"R"}
digits={"P":4,"Q":6,"R":9}

def trace(x):
    assert x>0 and x%2
    y=(x+1)//2
    word=""
    while len(word)<256:
        a=[]
        for _ in range(3):
            z=3*x+1
            v=(z&-z).bit_length()-1
            x=z>>v
            a.append(v)
        if tuple(a) not in blocks:
            assert (y%16) not in (4,5,14)
            return word,tuple(a),y
        ch=blocks[tuple(a)]
        assert 16*((x+1)//2)-27*y==digits[ch]
        y=(x+1)//2
        word+=ch
    raise AssertionError("trace longer than expected")

def hankel_rank(d,r):
    rows={}
    for i in range(len(d)-r):
        row=list(map(F,d[i:i+r+1]))
        for j in sorted(rows):
            if row[j]:
                row=[v-row[j]*w for v,w in zip(row,rows[j])]
        k=next((j for j,v in enumerate(row) if v),None)
        if k is not None: rows[k]=[v/row[k] for v in row]
        if len(rows)==r+1:break
    return len(rows)

def read(bits):
    data=Path(__file__).with_name("H1_search.txt").read_text(encoding="utf-8-sig")
    group=data.split("bits="+str(bits)+" ")[1].split("PASS")[0].splitlines()
    levels={}
    tail={}
    for line in group:
        a=line.split()
        if not a:continue
        if a[0]=="empty": empty=int(a[1])
        if a[0] not in ("level","tail"): continue
        x=int(a[-2]);w=a[-1];j=int(a[1])
        assert x<2**(bits+1) and trace(x)[0]==w
        # Independent reconstruction from the negative rational sum.
        Q=16**len(w)
        t=0
        for ch in reversed(w):
            t=((16*t-digits[ch])*pow(27,-1,Q))%Q
        assert t==(x+1)//2
        if a[0]=="level":
            assert j not in levels and len(w)>=j
            levels[j]=(int(a[2]),x)
        else:
            assert x not in tail and len(w)==j
            tail[x]=j
    assert set(levels)==set(range(min(levels),empty))
    for j in range(min(tail.values()),empty):
        S=[x for x,v in tail.items() if v>=j]
        assert (len(S),min(S))==levels[j]
    assert max(tail.values())==empty-1
    top=levels[empty-1][1]
    w,exit_block,y=trace(top)
    d=[digits[c] for c in w]
    r=(len(w)-1)//2
    print('odd x < 2^',bits+1,'empty',empty,'top x',top,'word',w,'exit',exit_block,
          'y at exit',y,'rank',hankel_rank(d,r),'of',r+1,'tails',len(tail))
    if bits==120:
        champions=sorted(x for x,j in tail.items() if j==49)
        assert empty==50 and len(champions)==3
        for x,target in zip(champions,[(1,2,3),(6,2,3),(2,2,2)]):
            w,leave,_=trace(x)
            assert leave==target and hankel_rank([digits[c] for c in w],24)==25
            print(x,leave,'rank 25/25')
    return levels,tail

def log_interval(x):
    x=F(x)
    assert x>=1
    s=0
    while x>=2: x/=2;s+=1
    def logsmall(t):
        z=(t-1)/(t+1)
        a=2*sum(z**(2*i+1)/(2*i+1) for i in range(35))
        return a,a+2*z**71/(71*(1-z*z))
    a,b=logsmall(F(2));c,d=logsmall(x)
    return a*s+c,b*s+d

def bounds():
    m=32768
    assert log_interval(F(27,16))[0]-F(1544,10000)*log_interval(27)[1]>F(143,10000)
    assert log_interval(16)[0]-F(1544,10000)*log_interval(27)[1]-F(22,10)>F(6,100)
    assert log_interval(F(155,1000)*m)[1]<F(m,1000)
    assert 12*log_interval(16*F(155,1000)*m)[1]<F(44,10000)*m
    # Small exhaustive sanity check for the bound on the number of words.
    for r in range(4):
        m=2*r+3
        num=sum(hankel_rank(d,r)<r+1 for d in product((4,6,9),repeat=m))
        assert num<=sum(3**(r+t) for t in range(r+1))
        print('m',m,'r',r,'deficient',num,'of',3**m)

if __name__=="__main__":
    bounds()
    l1,t1=read(112)
    l2,t2=read(120)
    for j,(n,x) in l1.items():
        if j in l2:
            assert l2[j][0]>=n and l2[j][1]==x
    for x,j in t2.items():
        if x<2**113:assert t1[x]==j
    print('PASS')

