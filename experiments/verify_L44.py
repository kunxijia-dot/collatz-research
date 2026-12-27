"""L44. Python 3.10+ standard library only. Run with assertions enabled."""
from bisect import bisect_right, bisect_left
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import gcd, isqrt, prod

assert __debug__
D = (4,6,9)
W = "494996646466469994644"
K = 41362511971118321371
A = 8170*K
M = A//2
P = (5,19,43,12043,351359,9775098383)
hard = (4085,12043,351359,9775098383)
easy = (817,215,95)
lam = F(27,16)
inv11 = pow(11,-1,27)


def C(w, c):
    a = 0
    for i,v in enumerate(w):
        a = 27*a + (int(v)-c)*16**i
    return a


def recover(B,c,g):
    # Read the last letter successively modulo 27.
    w = ""
    for i in reversed(range(g)):
        d = (B*pow(16,-i,27)+c) % 27
        assert d in D
        B = (B-(d-c)*16**i)//27
        w = str(d)+w
    assert B == 0 and int(w[-1]) != c
    return w


def halves(c,g):
    k = g//2
    left = [0]
    right = [0]
    for j in range(g):
        unit = 16**j*27**(g-1-j)
        if j < k:
            left = [s+(x-c)*unit for s in left for x in D]
        else:
            right = [s+(x-c)*unit for s in right for x in D if j != g-1 or x != c]
    return left, right


def candidates(c, halves_pair, d, upper=None):
    left,right = halves_pair
    buckets = defaultdict(list)
    for x in left:
        buckets[x%(11*d)].append(x)
    if upper is not None:
        for xs in buckets.values():
            xs.sort()
    target = d*(c*(A//d)*pow(6,-1,11)%11)
    for a in right:
        xs = buckets.get((target-a)%(11*d),())
        if upper is None:
            for x in xs:
                if x+a>0:
                    yield x+a
        else:
            for x in xs[bisect_right(xs,-a):bisect_left(xs,upper-a)]:
                yield x+a


def back(U,k):
    # U = 11z. Uses only U mod 27**k. Return the chronological prefix.
    w = ""
    for _ in range(k):
        d = 16*U*inv11 % 27
        if d not in D:
            return None
        w = str(d)+w
        U = (16*U-11*d)//27
    return w


def first_count(r,c):
    # Count residues t mod 27 allowing a first reverse step for the
    # companion but no first reverse step for the original.
    return sum(back(r*t-c,1) is not None and back(A*t-6,1) is None for t in range(27))


@lru_cache(None)
def second_count(r,c):
    # The nonunit cases require two steps before the filter separates.
    return sum(back(r*t-c,2) is not None and back(A*t-6,1) is None for t in range(27**2))


def short_sets(B,k):
    assert B%27==12
    mod=27**k//3
    out=set()
    for digits in product(D,repeat=k):
        delta=11*C(digits,6)
        if delta%3:continue
        t=(delta//3)*pow(16**k*(B//3),-1,mod)%mod
        if back(A*t-6,1):continue
        assert back(B*t-6,k)=="".join(map(str,digits))
        out.add(t)
    return out


def checks():
    assert C(W,6)==A and A%27==1 and A%11 and prod(P)==M
    assert all(all(p%j for j in range(2,isqrt(p)+1)) for p in P)
    assert all(back(A*t-6,1) is None for t in (1,2441,47153))
    allowed = set()
    for c in (4,6):
        for d in D:
            if d!=c:
                r=(d-c)*16**20 % 27
                ts=[t for t in range(27) if back(r*t-c,1) and not back(A*t-6,1)]
                allowed.update(ts)
                print("first",c,d,r,ts)
    assert allowed=={5,9,11,17,18,20}
    assert {(A*t-6)*inv11%27 for t in allowed}=={1,6,15,16,22,25}
    for g in range(1,9):
        for c in (4,6):
            hs = halves(c,g)
            for d in (1,5,95,4085):
                vals = [C(w,c) for w in product(D,repeat=g) if w[-1]!=c]
                brute = [x for x in vals if x>0 and x%d==0 and (6*x-c*A)%11==0]
                assert sorted(brute)==sorted(candidates(c,hs,d))
                assert sorted(x for x in brute if x<27**(g-1))==sorted(candidates(c,hs,d,27**(g-1)))
    print("Prime factors, residue checks and small comparisons passed.")


def scan():
    hs = {c:halves(c,21) for c in (4,6)}
    small = [(B,c) for c,h in hs.items() for B in candidates(c,h,1,A)]
    assert len(small)==601
    assert all((6*B-c*A)%11==0 and 0<B<A for B,c in small)
    assert all(C(recover(B,c,21),c)==B for B,c in small)
    print("B<A",len(small),Counter(gcd(B,M) for B,c in small))
    assert all(any(e%gcd(B,M)==0 for e in easy) for B,c in small)
    for e in easy:
        good = sorted((B,c) for B,c in small if B%e==0)
        B,c = good[0]
        print("divisor",e,len(good),"best",B,c,recover(B,c,21),float(F(B,A)))
    assert [sum(B%e==0 for B,c in small) for e in easy]==[1,6,3]
    first = {(r,c):first_count(r,c) for c in (4,6) for r in range(27)}
    thresholds = [A*27**i//16**i for i in range(1,32)]
    short=[]
    for d,expected in zip(hard,(347801,84543,2948,1)):
        counts = Counter()
        price = Counter()
        after = Counter()
        failures = Counter()
        n = self_hits = 0
        least = None
        for c,h in hs.items():
            for B in candidates(c,h,d):
                n += 1
                assert B>=A and B%d==0 and (6*B-c*A)%11==0 and B%9
                if B==A:
                    self_hits += 1
                    assert c==6
                    continue
                k = bisect_left(thresholds,B)+1
                assert A*27**(k-1)<=B*16**(k-1) and A*27**k>B*16**k
                counts[k]+=1
                assert k>=4
                price[k]+=second_count(B%729,c)*3**(k-2)
                if k<=5 and first[B%27,c]:
                    short.append((k,B,c))
                if first[B%27,c]:
                    after[k]+=1
                    if least is None or B<least[0]:
                        least = (B,c,k)
                # T = 1 mod 27. Check the first reverse step.
                U=B-c
                for j in range(1,2):
                    digit=16*U*inv11%27
                    if digit not in D:
                        failures[j]+=1
                        break
                    U=(16*U-11*digit)//27
                else:
                    raise AssertionError((B,c,k))
        assert (n,self_hits)==(expected,1)
        bound = sum((F(v,27**k) for k,v in price.items()),F(0))
        print("d",d,"total",n,"min/max k",min(counts,default=0),max(counts,default=0),
              "not killed by first",sum(after.values()),"union",bound,float(bound))
        print("failure depths",sorted(failures.items()),"first",least)
        assert sum(failures.values())==n-1
        if d==4085:
            assert least==(2730852803926106271505920,6,4)
        assert bound < {4085:F(173,10**6),12043:F(16,10**9),
                        351359:F(3,10**14),9775098383:F(1,10**16)}[d]


    assert sorted(short)==[(4,2730852803926106271505920,6),(5,3718100193278430689928750,6)]
    X,Y=[short_sets(B,k) for k,B,c in sorted(short)]
    print("short sets",len(X),len(Y),"overlap",sum(t%(27**4//3) in X for t in Y))
    print("combined",len(X)*27+len(Y)-sum(t%(27**4//3) in X for t in Y))
    assert len(X)==27 and len(Y)==81 and not any(t%(27**4//3) in X for t in Y)
    assert 2441 in X and 47153 in Y


def crt(a,m,b,n):
    assert gcd(m,n)==1
    return a+m*((b-a)*pow(m,-1,n)%n)


def orbit(y,n):
    assert y>0
    out = ""
    for _ in range(n):
        z=(27*y+15)//16
        out+=str(16*z-27*y)
        y=z
    return out


def single_case(order,t,L,d,block=None,prefix=None):
    def expand(w):
        return "".join(w if j=="1" else "6" for j in order)
    word=expand(W)
    N=len(word)
    r=-C(word,0)*pow(27,-N,16**N)%16**N
    # 11y+6 = A*T. Specify its odd common factors exactly.
    r=crt(r,16**N,(M//d-6)*pow(11,-1,M)%M,M)
    r=crt(r,16**N*M,(A*t-6)*pow(11,-1,27**L)%27**L,27**L)
    assert orbit(r,N)==word
    T=F(11*r+6,A)
    assert T.denominator==d and (T.numerator-t*d)%27**L==0
    assert back(11*r,1) is None
    if block:
        B=C(block,6)
        assert gcd(B,M)==4085 and B>A and not (6*B-6*A)%11
        z=(B*T-6)/11
        assert z.denominator==1 and z>r
        z=int(z)
        assert orbit(z,N)==expand(block)
        assert back(11*z,L)==prefix
        x,rem=divmod(16**L*z-C(prefix,0),27**L)
        assert not rem and 0<x<r
        assert orbit(x,N+L)==prefix+expand(block)
        assert lam**(L-1)<F(B,A)<lam**L
    return N


def witnesses():
    examples=[(2441,4,"664949949644664469649","9469"),
              (47153,5,"499444664669646946949","69669")]
    for t,k,w,prefix in examples:
        for i in range(3):
            u=t+i*(27**k//3)
            assert back(C(w,6)*u-6,k)==prefix and back(A*u-6,1) is None
        B=C(w,6)
        print("new",t,k,"input residue",(A*t-6)*pow(11,-1,27**k//3)%(27**k//3),
              "ratio",F(B,A)/lam**k,float(F(B,A)/lam**k))
        assert back(B*t-6,k)==prefix
    n=0
    for m in range(1,6):
        for o in product("01",repeat=m):
            order="".join(o)
            if "1" not in order:continue
            for args in examples:
                single_case(order,args[0],args[1],4085,*args[2:])
            for d in hard:
                single_case(order,1,1,d)
            n+=1
    print("orders",n,"finite inputs",6*n)
    assert n==57


if __name__=="__main__":
    checks()
    scan()
    witnesses()
    print("All finite checks passed.")
