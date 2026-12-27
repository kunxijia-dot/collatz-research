"""H1 in the 4/3 Collatz strip. Python 3.9+. No dependencies.
Default: check the reported witness and build a longer finite prefix.
--full: exhaustive positive odd n < 2**73, followed by direct tests to m=6.
--small: exhaustive positive odd n < 2**21 for a quick regression test.
All counts concern aligned triples of odd-to-odd Collatz steps only.
"""
import sys
from time import perf_counter
start=perf_counter()
B={7:19,27:23,9:29}
A={(1,1,2):'P',(1,2,1):'Q',(2,1,1):'R'}
def step(x):
    a=[]
    for _ in range(3):
        t=3*x+1
        s=(t&-t).bit_length()-1
        x=t>>s
        a.append(s)
    return A.get(tuple(a)),x
def trace(x):
    w=''
    while True:
        b,y=step(x)
        if not b:return w,x,y
        w+=b
        x=y
# The next three lifts of a prefix, and a deliberately non-stabilizing tail.
def lifts(m,r,x):
    # x is state after m blocks for the least representative r.
    choices={}
    for t in range(16):
        z=x+2*27**m*t
        letter,y=step(z)
        if letter:
            choices[letter]=(t,r+q_m(m)*t,y)
    assert len(choices)==3
    return choices

def q_m(m):
    return 2*16**m

def example(r, rounds=12):
    word,x,_=trace(r)
    m=len(word)
    assert 0<r<q_m(m)
    print('Start',r,'blocks',m,word,'exit state',x,'residue',x%32)
    choices=lifts(m,r,x)
    for letter,(t,rr,y) in sorted(choices.items()):
        print('extension',letter,'t =',t,'new start =',rr)
        assert t>0
        z=rr
        for expected in word+letter:
            b,z=step(z)
            assert b==expected
        assert z==y
    for k in range(1,rounds+1):
        bits=bin(k)[2:].translate(str.maketrans('01','PQ'))
        row='R?'+bits
        for letter in row:
            choices=lifts(m,r,x)
            if letter=='?':
                letter='P' if choices['P'][0] else 'Q'
                assert choices[letter][0]>0
            t,r,x=choices[letter]
            word+=letter
            m+=1
        print('k =',k,'suffix',word[-len(row):],'blocks',m,'start bits',r.bit_length())
    z=r
    for expected in word:
        b,z=step(z)
        assert b==expected
    assert z==x

example(2535019723344041406505)
if '--full' not in sys.argv and '--small' not in sys.argv:
    sys.exit(0)
D=18 if '--full' in sys.argv else 5
# At depth m, q[m]=2*16**m. Lifting r to r+t*q[m] changes
# the state x by 2*27**m*t, so each legal c yields one t modulo 16.
X=2*16**D
tab=[]
for m in range(D):
    u=pow(27,m)
    tab.append([tuple((t,(c+54*u*t)) for t in range(16) if (c:=B.get((s+2*u*t)%32)) is not None) for s in range(32)])
q=[2*16**m for m in range(D+1)]
counts=[0]*160
mins=[X]*160
sets=[set() for _ in range(7)]
def visit(m,r,x):
    if m<=6:sets[m].add(r)
    if r<mins[m]:mins[m]=r
    if m==D:
        while (c:=B.get(x%32)) is not None:
            m+=1
            if m>=28: print("candidate",m,r,trace(r),flush=True)
            counts[m]+=1
            if r<mins[m]:mins[m]=r
            x=(27*x+c)>>4
    else:
        w=q[m]
        a=27*x
        for t,v in tab[m][x%32]:
            visit(m+1,r+w*t,(a+v)>>4)
visit(0,1,1)
for m in range(D+1):counts[m]=3**m*16**(D-m)
for i,v in enumerate(counts):
    if v==0:
        print('empty',i,perf_counter()-start,flush=True)
        break
    print(i,v,mins[i],trace(mins[i]),flush=True)
for m in range(1,min(6,D)+1):
    check=set()
    for r in range(1,q[m],2):
        x=r
        for _ in range(m):
            b,x=step(x)
            if not b:break
        else:check.add(r)
    assert check==sets[m] and len(check)==3**m
    print('checked',m,len(check),perf_counter()-start,flush=True)

if D==18:
    assert counts[26:31]==[603,114,17,3,0]
    assert mins[29]==2535019723344041406505

