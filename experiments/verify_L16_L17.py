"""Independent finite checks for the L16-L17 review. Python 3.9+, no dependencies.
Run: python verify_L16_L17.py. Do not use -O. All asserted comparisons
are made over integers or rational intervals. Printed decimals are illustrative.
A finite test is not an asymptotic proof.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial, gcd

if not __debug__:
    raise RuntimeError("Please rerun without -O.")
A = tuple(i for i in range(16) if i % 4 != 3)
B = (4, 6, 9)

def atan1(d, N=17):
    x = F(1, d)
    s = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(N))
    t = s + (-1)**N*x**(2*N+1)/(2*N+1)
    return min(s,t), max(s,t)

# Machin identity, followed by outward rounding onto a rational grid.
l,h = atan1(5)
u,v = atan1(239)
T = 10**20
PLO, PHI = F(int((16*l-4*v)*T),T), F(1+int((16*h-4*u)*T),T)
assert 3 < PLO < PHI < 4

@lru_cache(None)
def cospi(r):
    """Closed enclosure for cos(pi*r). Taylor at a rational argument;
    the uncertainty in pi costs at most the absolute input error."""
    r = abs((F(r)+1)%2-1)
    x = PLO*r
    s = sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(19))
    err = x**38/factorial(38) + (PHI-PLO)*r
    return s-err, s+err

def lnbase(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    n = 25
    s = 2*sum(z**(2*j+1)/(2*j+1) for j in range(n))
    return s,s+2*z**(2*n+1)/((2*n+1)*(1-z*z))

@lru_cache(None)
def ln(x):
    x = F(x)
    assert x >= 1
    k = 0
    while x>=2:
        x /= 2
        k += 1
    a,b = lnbase(x)
    c,d = lnbase(F(2))
    return a+k*c,b+k*d

def constants():
    for r,cap in [(43,F(799,1000)),(28,F(562,1000))]:
        a,b=cospi(F(4,r))
        c,d=cospi(F(8,r))
        assert min(a,c)>0 and b*d<cap
    assert (1+2*cospi(F(3,8))[1])/3<F(59,100)
    assert F(4,54)<F(3,5)**2
    assert 27**6>16**7
    assert (1-8*F(16,27)**12)/27>F(1,28)
    assert F(11,5)*F(19,20)*ln(F(5,3))[0]>1
    assert ln(100)[0]>F(11,5)*ln(7)[1]
    print("Original bounds, injection and Holder margins: PASS")

def normdigits(D):
    g = 0
    for d in D:
        g = gcd(g,d-D[0])
    return g,tuple((d-D[0])//g for d in D)

def beta_case(p,q,D,eta,cap,R):
    """Prove b_* < cap, R_0 < R and log(1/eta)*log(1/cap) > log R."""
    p = abs(p)
    assert p>q>1 and gcd(p,q)==1 and len({d%q for d in D})==len(D)>=2
    g,E = normdigits(D)
    hi=[]
    for k in range(1,p):
        hi.append(sum(cospi(F(2*k*(d-e),p))[1] for d in E for e in E)/len(E)**2)
    assert max(hi)<cap**2
    assert ln(p)[1]<R*ln(F(p,q))[0]
    diff=ln(1/eta)[0]*ln(1/cap)[0]-ln(R)[1]
    assert diff>0
    print("%d/%d, |D|=%d: b_* < %s; eta=%s; strict log margin about %.7f" %
          (p,q,len(D),cap,eta,float(diff)))

def direct(p,q,D,m):
    """Integer iteration; arbitrary offsets with distinct residues allowed."""
    lookup = {d%q:d for d in D}
    S=set()
    for n in range(q**m):
        y=n
        for _ in range(m):
            d=lookup.get((-p*y)%q)
            if d is None:
                break
            y=(p*y+d)//q
        else:
            S.add(n)
    return S

def word_check(p,q,D,m):
    """Compare iteration, modular inverses and normalized Fourier exponents.
    Equality of exponent multisets modulo Q verifies the polynomial identity
    at every Q-th root of unity, without any numerical FFT."""
    Q=q**m
    S=direct(p,q,D,m)
    assert len(S)==len(D)**m
    C=[(-q**j*pow(p,-j-1,Q))%Q for j in range(m)]
    sums={0}
    for c in C:
        sums={(x+c*d)%Q for x in sums for d in D}
    assert S==sums
    g,E=normdigits(D)
    base=(D[0]*sum(C))%Q
    # Reconstruct the exponents in the opposite order using the phase recursion.
    z=pow(p,-m,q**m)
    V={base}
    for i in range(1,m+1):
        a=z%q**i
        V={(v-g*a*(q**(m-i))*e)%Q for v in V for e in E}
        z=(z*p)%Q
    assert V==S
    return len(S)

def first_step_check(p,q,offsets,S,m):
    """Align j=1,...,m with a free first digit, also on negative inputs."""
    assert len(offsets)==q and all((p*r+d)%q==0 for r,d in enumerate(offsets))
    Q=q**(m+1)
    D=[offsets[r] for r in S]
    words={0}
    for j in range(m+1):
        c=-q**j*pow(p,-j-1,Q)
        words={(x+c*d)%Q for x in words for d in (D if j else offsets)}
    assert len(words)==q*len(S)**m
    for n in range(-Q,Q):
        y=n
        for j in range(m):
            y=(p*y+offsets[y%q])//q
            if y%q not in S:
                assert n%Q not in words
                break
        else:
            assert n%Q in words

def centered(a,b):
    return (a+b//2)%b-b//2

def code_check(p,q,D,L,R,m):
    """Exhaust all small input frequencies with 0<=g*h<q^L."""
    g,_=normdigits(D)
    end=R*L
    assert end<=m and abs(p)**(end-L)>q**end
    codes=set()
    for h in range((q**L-1)//g+1):
        a=[centered(g*h*pow(p,-(m-i+1),q**i),q**i) for i in range(L,end+1)]
        code=[]
        for k in range(end-L):
            z=p*a[k]-a[k+1]
            v=q**(L+k)
            assert z%v==0
            code.append(z//v)
        assert (any(code))==(h!=0)
        assert tuple(code) not in codes
        codes.add(tuple(code))
    return len(codes)

def main():
    constants()
    beta_case(27,16,A,F(1,20),F(21,40),F(63,10))
    beta_case(27,16,B,F(1,10**7),F(889,1000),F(63,10))
    beta_case(4,3,(0,1),F(1,100),F(708,1000),F(482,100))
    beta_case(9,8,(0,1),F(1,10**21),F(94,100),F(187,10))
    for p,q,D,m in [(27,16,A,5),(27,16,B,5),(9,8,(0,1),5),
                    (4,3,(0,1),8),(-7,5,(-6,0,6),6),(5,4,(0,2),7)]:
        sizes=[word_check(p,q,D,j) for j in range(1,m+1)]
        print("Direct and symbolic checks",p,q,D,sizes)
    checks = [(27,16,A,3,7,21),(27,16,B,3,7,36),(9,8,(0,1),3,19,61),
              (4,3,(0,1),5,5,33),(-7,5,(-6,0,6),5,6,30),(5,4,(0,2),5,8,40)]
    print("Injective frequency ranges:",[code_check(*case) for case in checks])
    # Structural check of the marker decoder for all binary masks of length 16.
    for mask in product([0,1],repeat=16):
        loc=[j for j,x in enumerate(mask) if x]
        prev=None
        for j in reversed(loc):
            marked=(j+12<len(mask) and not any(mask[j+1:j+13]))
            if not marked:
                assert j>=len(mask)-12 or (prev is not None and prev-j<=12)
            prev=j
    print("All 65536 binary position masks: PASS")
    first_step_check(4,3,(0,2,1),{1,2},7)
    first_step_check(-7,5,(-5,12,-6,6,-2),{1,2,3,4},5)
    print("Free first digit, both signs of input: PASS")
    print("All finite tests passed.")

if __name__=="__main__":
    main()

