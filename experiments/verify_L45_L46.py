"""L45-L46. Exact finite checks, Python 3.10+ with assertions on."""
from fractions import Fraction as F
assert __debug__
from itertools import product
from collections import defaultdict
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

def interval(r):
 s,c,h,B=r
 return sorted([F(-B,16*A*h),F(16*A-B,16*A*h)])

def classify():
 groups=defaultdict(list)
 total=0
 hs=set()
 special=[]
 for r in rows():
    s,c,h,B=r
    total+=1
    for v in (0,16**21,27**21):
        assert not 0<B+h*v<16*A
    if not h:
        continue
    hs.add(abs(h))
    assert B%351359 and B%9775098383
    if not B%12043:special.append(s)
    key=(16*c*A-6*B)*pow(h,-1,11)%11
    groups[key].append(r)
 assert hs=={1,2,3,4,5,6,7,8,10} and special==['996496649']
 assert total==19683 and sum(map(len,groups.values()))==16038
 print("rules",total,"nonlinear",sum(map(len,groups.values())))
 triples=set()
 for g in groups.values():
    live=set()
    # At a common endpoint remove the intervals ending before adding any.
    for x,i,r in sorted((x,i,r) for r in g for x,i in zip(interval(r),[1,-1])):
        if i>0:live.add(r)
        else:live.remove(r)
        assert len(live)<=3
        if len(live)==3:triples.add(tuple(sorted(live)))
    assert not live
 assert len(triples)==5
 return sorted(triples)


def orbit(y,n):
 out=[]
 for i in range(n):
    t=(27*y+15)//16
    out.append(16*t-27*y)
    y=t
 return tuple(out)


def seed(w):
 return -C(w,0)*pow(27,-len(w),16**len(w))%16**len(w)


def apply(s,ds):
 f=dict(zip(E,map(int,s)))
 return tuple(f[p] for p in zip(ds,ds[1:]))


def theory_check():
 assert A==337931722804036685601070 and E==list(product(D,repeat=2))
 for s,c,h,B in rows():
    f=dict(zip(E,map(int,s)))
    # Directly apply the rule on the intervals from one position before
    # the first W through the end of the last W, inclusive.
    assert C(apply(s,(6,)+W+(6,)),c)==B
    assert C(apply(s,(6,)+W+W+(6,)),c)==B*(27**21+16**21)+h*16**21*27**21
    for k in (1,2):
        x=(6,)+W*k+(6,)
        assert apply(s,x)[0]==f[6,4]
 print("single and double long-block formulas passed")


def finite_triples(triples):
 # First four rows use z/y near 1/2. Last row uses z/y near 2/3.
 for j,tr in enumerate(triples):
    s,t,u=[r[0] for r in tr]
    print("triple",j+1,s,t,u)
    for (a,b),i,l,r in zip(E,map(int,s),map(int,t),map(int,u)):
        if j<4:
            assert 2*l==5*i-2*a and 2*r==3*i and i%2==0
        else:
            assert 2*l==5*i-3*a and 2*r==5*i-5*a+2*b and (i-a)%2==0
    for lead in [(),(6,)*3]:
        ds=lead+W+W+(6,)*4+W+(6,)*2
        n=len(ds)-1
        assert set(zip(ds,ds[1:]))==set(E)
        # Use two extra known input digits to ensure parity at the last state.
        inp=ds+(6,)
        y=seed(inp)+100*16**len(inp)
        z0=seed(apply(s,inp))
        target=y//2 if j<4 else 2*y//3
        z=z0+(target-z0)//(16**len(ds))*16**len(ds)
        yy=(27*y+15)//16
        v=(5*z-2*y)//2 if j<4 else (5*z-3*y)//2
        w=3*z//2 if j<4 else (5*z-5*y)//2+yy
        assert orbit(y,len(inp))==inp
        assert len({y,z,v,w})==4
        for code,x in zip((s,t,u),(z,v,w)):
            assert 0<x<y and orbit(x,n)==apply(code,ds)
        print("  digits",n,"ratios",*(round(x/y,6) for x in (z,v,w)))


def verify_convolution():
 # Check the normalized response and initial boundary correction modulo 16**N.
 rules=list(rows())
 for m in range(1,5):
    for order in product((0,1),repeat=m):
        ds=()
        marks=set()
        for t in order:
            ds+=W if t else (6,)
            if t:marks.add(len(ds)-1)
        ds+=(6,6)
        n=len(ds)-1
        eta=tuple(int(i in marks and i+21 in marks) for i in range(len(ds)))
        # Infinite tail is extended by 6s (only used for a modular check).
        mod=16**n
        Y=11*seed(ds+(6,))+6
        R=(11*seed(eta))%mod
        # Clear A, so the identity is an integer congruence.
        for s,c,h,B in rules[::137]:
            z=seed(apply(s,ds))
            f=dict(zip(E,map(int,s)))
            delta=11*(f[6,4]-c)*order[0]
            assert (16*A*(11*z+c)-B*Y-A*delta-16*A*h*R)%mod==0
 print("boundary and interaction formula passed")


def rank_mod(matrix,p=1000003):
 a=[row[:] for row in matrix]
 k=0
 for j in range(len(a[0])):
    i=next((i for i in range(k,len(a)) if a[i][j]%p),None)
    if i is None:continue
    a[i],a[k]=a[k],a[i]
    inv=pow(a[k][j],-1,p)
    for i in range(k+1,len(a)):
        q=a[i][j]*inv%p
        if q:
            for t in range(j,len(a[i])):
                a[i][t]=(a[i][t]-q*a[k][t])%p
    k+=1
 return k


def rank_check():
 # Diagnostic only. General ceiling orbits here are NOT required to stay in D.
 assert all(1000003%i for i in range(2,1001))
 for r in (10,24,40):
    n=next(j for j in range(100*r) if 27**(j+r)>16**(j+3*r))-1
    m=2*(r+1)
    x=orbit(1,n+r+m)
    for seed0 in (2,5):
        y=orbit(seed0,n+r+m)
        H=[list(x[i:i+r+1]+y[i:i+r+1]) for i in range(n,n+m)]
        rk=rank_mod(H)
        print("rank example",r,n,seed0,len(H[0]),rk)
        assert rk==(r+2 if seed0==2 else m)


if __name__=="__main__":
 triples=classify()
 theory_check()
 finite_triples(triples)
 verify_convolution()
 rank_check()
 print("All finite checks passed.")
