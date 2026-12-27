"""L52, exact integer checks. Python 3.10+ standard library.
Use python -B verify_L52.py --jobs 4 to run the entire calculation.
For a shorter smoke test run python -B verify_L52.py --quick.
"""
from bisect import bisect_left, bisect_right
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, gcd
from time import perf_counter

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

DIG = (4, 6, 9)
PAIR = {a-b:(a,b) for a in DIG for b in DIG if a!=b}
NZ = tuple(PAIR)
DIFF = (0,)+NZ
READ = {d%16:d for d in DIFF}
assert len(READ)==7 and len({d%27 for d in DIFF})==7

def C(w):
    a=0
    for i,k in enumerate(w):
        a=27*a+(int(k) << (4*i))
    return a

def word(*gaps):
    return '494996646466469994644'.join('6'*g for g in gaps)

CASES = [(word(1,0,2,1,1,3,10),word(5,6,4,17,5,1)),
         (word(1,0,2,1,0,1,14),word(5,16,16,1,10))]

def params(U,V):
    n,m=len(U),len(V)
    u,v=C(U),C(V)
    d,e=27**n-16**n,27**m-16**m
    return n,m,u,v,d,e,u*e-v*d

n,m,u,v,d,e,X=params(*CASES[0])
N=n+m
M,rem=divmod(X,32*27*4085)
assert rem==0 and M>0 and gcd(M,6)==1 and (n,m)==(144,143)
def positions(F):
    # The sieve fixes group I throughout. canonical() handles either group.
    ell=max(F)+1 if F else 0
    return ell, set(range(N)).difference(F) | {N+i for i in F}

@lru_cache(None)
def first4(H):
    ok=bytearray(65536)
    for w in product(DIFF,repeat=4):
        ok[C(w)*pow(27,H-4,65536)%65536]=1
    assert sum(ok)==7**4
    return ok

@lru_cache(None)
def last4(H):
    ok=bytearray(27**4)
    for w in product(DIFF,repeat=4):
        ok[C(w)*pow(16,H-4,27**4)%(27**4)]=1
    assert sum(ok)==7**4
    return ok

def decode(T,H):
    start=T
    out=[]
    for i in range(H):
        w=READ.get((T*pow(27,1-H+i,16))%16)
        if w is None:
            return None
        out.append(w)
        T=(T-w*27**(H-1-i))//16
    if T:
        return None
    assert C(out)==start
    return out

@lru_cache(3)
def side(length,seq,rev,H):
    # Each value is a sum of active terms modulo M. The other terms vanish.
    arr=[0]
    for i,forced in seq:
        if rev:
            weight= -16**(H+i)*pow(27,-1-i,M)%M
        else:
            weight= 27**(H+length-1-i)*pow(16,i-length,M)%M
        use=NZ if forced else DIFF
        shifts=[(w*weight)%M for w in use]
        arr=[(v+s)%M for s in shifts for v in arr]
    if not rev:
        arr.sort()
    return arr

def sieve(F,offset=0):
    # Use an enlarged middle alphabet, allowing nonzero values even at blank slots.
    # Equality to zero is enforced at all blank prefix and suffix positions.
    ell,Gamma=positions(F)
    L=N+ell
    a,b=6+len(F)+offset,6+ell-len(F)-offset
    H=L-a-b
    assert H==275
    A=tuple((i,i==0) for i in range(a) if i in Gamma)
    B=tuple((i-L+b,ell>0 and i==L-1) for i in range(L-b,L) if i in Gamma)
    assert (len(A),len(B)) in ((6,6),(7,6),(6,7),(7,5),(5,7))
    left=side(a,A,False,H)
    right=side(b,B,True,H)
    band=5*(27**H-16**H)//11
    assert 2*band<M
    table=first4(H)
    tail=last4(H)
    count=quick=0
    hits=[]
    # x is the right residue in [0,M). The middle integer must be
    # x - z (mod M) in [-band, band]. List every possible lift exactly once.
    for x in right:
        centers=(x,) if band<=x<M-band else ((x,x+M) if x<band else (x,x-M))
        for c in centers:
            l=bisect_left(left,c-band)
            r=bisect_right(left,c+band,l)
            count+=r-l
            for z in left[l:r]:
                val=c-z
                if table[val&65535] and tail[val%531441]:
                    quick+=1
                    w=decode(val,H)
                    if w is not None:
                        hits.append((z,x,w))
    return a,b,H,count,quick,hits

def check_one(F):
    a,b,H,total,short,hits=sieve(F)
    assert H==275
    if F:
        assert hits==[], (F,len(hits))
    else:
        U,V=CASES[0]
        A,B=U[1:]+'6',V[1:]+'6'
        w=[int(i)-int(j) for i,j in zip(A+B,B+A)]
        assert C(w)*16==X*27 and C(w)%M==0
        expected=[]
        for sign in (1,-1):
            g=[i*sign for i in w]
            p=C(g[:a])*27**H*pow(16,-a,M)%M
            q=-C(g[-b:])*16**H*pow(27,-b,M)%M
            expected.append((p,q,g[a:-b]))
        assert sorted(hits)==sorted(expected)
        assert len(set(side(a,tuple((i,i==0) for i in range(a)),False,H)))==6*7**5
        assert len(set(side(b,tuple((i,False) for i in range(b)),True,H)))==7**6
    return 1,total,short,len(hits)

def bucket(ell):
    if ell==0:
        yield set()
    elif 2<=ell<=9:
        for mask in range(1<<(ell-2)):
            yield {ell-1} | {i for i in range(1,ell-1) if mask>>(i-1)&1}
    elif 10<=ell<=m:
        yield {ell-1}
    else:
        raise ValueError(ell)

def batch(bounds):
    start=perf_counter()
    results=[]
    for ell in bounds:
        for subset in bucket(ell):
            results.append(check_one(subset))
    ans=tuple(map(sum,zip(*results)))
    print(bounds[0],bounds[-1],ans,"seconds",round(perf_counter()-start,2),flush=True)
    return ans

def slots(n,m,F):
    # The terms contributed by U and V in a single placement.
    return tuple(sorted((set(range(g))|{g+i for i in F})-F) for g in (n,m))

def closure(n,m,S):
    out=set(S)
    stack=list(S)
    while stack:
        i=stack.pop()
        for g in (n,m):
            if i>=g and i-g not in out:
                stack.append(i-g)
                out.add(i-g)
    return frozenset(out)

def modulo11(n,m,u,v,cu,cv):
    return (v*pow(27,n-1,11)*sum(cu.values())-
            u*pow(27,m-1,11)*sum(cv.values()))%11

def canonical(n,m,value):
    """Input value=s*X as a Fraction. Return minimal and maximal F and minimal labels."""
    assert gcd(n,m)==1 and n!=m and min(n,m)>=2
    N=n+m
    if not value:
        return None
    cap=(n-1)*(m-1)
    den=value.denominator
    ell=0
    while den>1 and ell<cap and den%3==0:
        den//=gcd(27,den)
        ell+=1
    if den!=1:
        return None
    W=value*27**ell
    assert W.denominator==1
    delta=decode(int(W),N+ell)
    if delta is None or delta[0]==0 or (ell and delta[-1]==0):
        return None
    supp={i for i,digit in enumerate(delta) if digit}
    low=closure(n,m,{i-N for i in supp if i>=N})
    if not supp.isdisjoint(low):
        return None
    # high is the complement of supp + <n,m> in the nonnegative integers.
    banned=set(supp)
    for i in range(cap):
        if i in banned:
            banned.update((i+n,i+m))
    high=frozenset(set(range(cap))-banned)
    assert low<=high
    I,J=slots(n,m,low)
    gamma=set(I)|{n+j for j in J}
    R={i%N:i for i in gamma}
    assert len(R)==N and supp<=gamma
    first=PAIR[delta[0]][0]
    a=first
    uv={}
    for i in range(N):
        pos=R[i*n%N]
        uv[pos]=a
        a-=delta[pos]
        if a not in DIG:
            return None
    if a!=first:
        return None
    return low,high,{i:uv[i] for i in I},{i:uv[n+i] for i in J}

def strip(q):
    for p in (2,3):
        while q%p==0:
            q//=p
    return q

def test_ratio(case,theta,y=None):
    """Positive rational ratio, up to powers of 27/16. Pass a Fraction.
    If y is omitted, check only the template and mod 11 conditions.
    This does not check that y is permanent or has the requested itinerary.
    """
    n,m,u,v,d,e,X=params(*case)
    theta=Fraction(theta)
    if theta<=0:
        return None
    def v2(z):
        return (z&-z).bit_length()-1
    order=v2(theta.numerator)-v2(theta.denominator)
    k=(order+5)//4
    if order-4*k not in (-5,-4):
        return None
    s=theta*Fraction(27,16)**k
    if y is not None and gcd(d*y+u,e*y+v)%strip(s.denominator):
        return None
    result=canonical(n,m,s*X)
    if result is None or modulo11(n,m,u,v,*result[2:]):
        return None
    return s,result

def direct(n,m,F,cu,cv):
    # Two independently computed quantities: weighted sum and exchange word.
    ell=max(F)+1 if F else 0
    def scaled(g,col):
        return sum(c*16**j*27**(ell+g-1-j) for j,c in col.items())
    scaled_val=scaled(n,cu)*(27**m-16**m)-scaled(m,cv)*(27**n-16**n)
    uv={**cu,**{n+i:c for i,c in cv.items()}}
    vu={**cv,**{m+i:c for i,c in cu.items()}}
    assert set(uv)==set(vu) and len(uv)==n+m
    assert C([uv.get(i,0)-vu.get(i,0) for i in range(n+m+ell)])==scaled_val
    return Fraction(scaled_val,27**ell)

def convolution(f,g):
    h=[0]*11
    for i,c in enumerate(f):
        for j,dj in enumerate(g):
            h[(i+j)%11]+=c*dj
    return h

def dist(vals):
    h=[0]*11
    for x in vals:
        h[x%11]+=1
    return h

def powers(vec,k):
    vs=[dist([0])]
    for _ in range(k):
        vs.append(convolution(vs[-1],vec))
    return vs

def tally(n,m,u,v):
    A=v*pow(27,n-1,11)%11
    B=-u*pow(27,m-1,11)%11
    U=powers(dist(A*x for x in DIG),n)
    V=powers(dist(B*y for y in DIG),m)
    E=powers(dist(A*x+B*y for x in DIG for y in DIG if x!=y),min(n,m))
    total=passing=paths=0
    for p in range(min(n,m)):
        np,rem=divmod(comb(n-1,p)*comb(m-1,p),p+1)
        assert rem==0
        paths+=np
        j=p+1
        hist=convolution(convolution(U[n-j],V[m-j]),E[j])
        assert sum(hist)==6**j*3**(n+m-2*j)
        total+=np*sum(hist)
        passing+=np*hist[0]
    assert paths*(n+m)==comb(n+m,n)
    brute=paths*6*3**(n+m-2)
    return brute,total,passing

def multiplicity(n,m,F,cu,cv):
    assert tuple(map(sorted,(cu,cv)))==slots(n,m,F)
    # Count all position sets (including redundant ones) for this slope.
    N=n+m
    uv={**cu,**{n+i:c for i,c in cv.items()}}
    vu={**cv,**{m+i:c for i,c in cu.items()}}
    anchors={i%N:i for i in uv if uv[i]!=vu[i]}
    assert anchors[0]==0 and len(uv)==N
    states={0:1}
    for k in range(1,N+1):
        target=anchors.get(k*n%N)
        nxt={}
        for r,count in states.items():
            for z in (r+n,r-m):
                if z>=0 and (target is None or target==z):
                    nxt[z]=nxt.get(z,0)+count
        states=nxt
    return states[0]
# L51, section 2, where 0 is an empty slot.
CERTS=[
    (5,
     '604464644444644646446446446444464464646446464464464644644466996969949966946446496444944996966499966669699496694444969699994446966469466469946669',
     '40964644464444646446464464446444464646446464464464646449964694669449699666969466444469444949499699466499499946994664466994469944464666646964666'),
    (19,
     '604464644444644646446446446444464464646446464464464644664666446999966964649946646996444649966469696646699499999644964669469664969694964494464646',
     '40964644464444646446464464446444464646446464464464646446964444669446464944666646949699944499669966694499496469496646996649969966446669494444669'),
]

def examples():
    for case in CASES:
        n0,m0,u0,v0,d0,e0,X0=params(*case)
        assert gcd(n0,m0)==1 and gcd(d0,e0)==11 and X0>0
        s,(lo,hi,cu,cv)=test_ratio(case,Fraction(1),y=2026)
        assert lo==set() and s==Fraction(27,16)
        assert direct(n0,m0,lo,cu,cv)==s*X0
        print("same tail",n0,m0,len(lo),len(hi),max(hi),multiplicity(n0,m0,lo,cu,cv))
        print("counts",tally(n0,m0,u0,v0))
        assert test_ratio(case,Fraction(2)) is None
    for i,A,B in CERTS:
        cu={j:int(c) for j,c in enumerate(A) if j!=1}|{n+1:6}
        cv={j:int(c) for j,c in enumerate(B) if j!=1}|{m+1:9}
        theta=direct(n,m,{1},cu,cv)/X
        s,(lo,hi,cc,dd)=test_ratio(CASES[0],theta*Fraction(27,16)**3)
        assert s==theta and lo=={1} and (cu,cv)==(cc,dd)
        print("L51",i,len(lo),len(hi),max(hi),multiplicity(n,m,lo,cu,cv))

def exhaustive(n,m):
    c=(n-1)*(m-1)
    u0,v0=6,8
    masks=[]
    for bits in range(1<<(c-1)):
        F=frozenset(i for i in range(1,c) if bits>>(i-1)&1)
        if closure(n,m,F)==F:
            masks.append(F)
    groups={}
    for F in masks:
        I,J=slots(n,m,F)
        for digits in product(DIG,repeat=n+m):
            if digits[0]==digits[n]:
                continue
            cu=dict(zip(I,digits))
            cv=dict(zip(J,digits[n:]))
            val=direct(n,m,F,cu,cv)
            g=groups.setdefault(val,{})
            assert F not in g
            g[F]=(cu,cv)
    passing=0
    for val,reps in groups.items():
        low,high,cu,cv=canonical(n,m,val)
        assert reps[low]==(cu,cv)
        assert {f for f in masks if low<=f<=high}==set(reps)
        assert multiplicity(n,m,low,cu,cv)==len(reps)
        residues={modulo11(n,m,u0,v0,a,b) for a,b in reps.values()}
        assert len(residues)==1
        passing+=int(0 in residues)
    actual=sum(map(len,groups.values())),len(groups),passing
    assert actual==tally(n,m,u0,v0)
    print("exhaustive",n,m,actual)

# (number of sets, pairs in the window, two four-digit tests, full middle)
RANGES=[[0],[2],[3],[4],[5],[6],[7],[8],[9],
        range(10,44),range(44,78),range(78,111),range(111,144)]
EXPECTED=[
    (1, 1653480, 294, 2),
    (1, 1418176, 248, 0),
    (2, 2835878, 492, 0),
    (4, 5667740, 948, 0),
    (8, 11338110, 1926, 0),
    (16, 22682714, 3798, 0),
    (32, 45348098, 7660, 0),
    (64, 107720150, 17662, 0),
    (128, 317448134, 52164, 0),
    (34, 337293558, 55470, 0),
    (34, 337308008, 56104, 0),
    (33, 327377068, 54180, 0),
    (33, 327378344, 54038, 0),
]

def audit_ranges():
    allsets=[frozenset(f) for rg in RANGES for ell in rg for f in bucket(ell)]
    assert len(allsets)==len(set(allsets))==390
    assert {frozenset([i]) for i in range(1,m)}<=set(allsets)
    for F in allsets:
        assert 0 not in F and closure(n,m,F)==F
        ell,gamma=positions(F)
        I,J=slots(n,m,F)
        assert set(I)|{n+i for i in J}==gamma==set(J)|{m+i for i in I}
        assert len(gamma)==N
    # Verify both end tables on signed synthetic middle words.
    H=275
    for seed in range(30):
        w=[DIFF[(i*i+seed*i+seed)%7] for i in range(H)]
        z=C(w)
        assert first4(H)[z%65536] and last4(H)[z%531441]
        assert decode(z,H)==w
    # Exercise the back-substitution method on a word which is not admissible.
    assert decode(27**(H-1),H) is None

def main():
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--jobs',type=int,default=1,help='worker count for full sieve')
    cli.add_argument('--quick',action='store_true',help='only ell=0,2,3 for the sieve')
    cli.add_argument('--recut',action='store_true',help='also change cuts for the ell=3 cases')
    args=cli.parse_args()
    if args.jobs<1:cli.error('jobs must be positive')
    examples()
    for i,j in [(2,3),(3,4),(5,2),(5,3)]:
        exhaustive(i,j)
    audit_ranges()
    ranges=RANGES[:3] if args.quick else RANGES
    if args.jobs==1:
        results=list(map(batch,ranges))
    else:
        from concurrent.futures import ProcessPoolExecutor
        import multiprocessing
        with ProcessPoolExecutor(max_workers=args.jobs,mp_context=multiprocessing.get_context('spawn')) as pool:
            results=list(pool.map(batch,ranges))
    assert results==EXPECTED[:len(ranges)]
    if args.recut:
        for F in bucket(3):
            for offset in (-1,1):
                a,b,H,count,short,hits=sieve(F,offset)
                assert not hits
                print('extra cuts',sorted(F),a,b,count,short)
    print('PASS', 'short run' if args.quick else 'all 390 sets',tuple(map(sum,zip(*results))))

if __name__=='__main__':
    main()
