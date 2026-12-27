"""L18--L19, 20 Dec 2026. Python 3.9+, standard library. Run without -O.
All proof constants use exact integer or rational inequalities.
Numerical output after a decimal point is only for reading.
"""
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from math import factorial

if not __debug__:
    raise RuntimeError("Run without -O.")

def atan_bounds(d):
    z = F(1, d)
    s = sum((-1)**j * z**(2*j+1)/(2*j+1) for j in range(16))
    return s, s + z**33/33

lo, hi = atan_bounds(5)
a, b = atan_bounds(239)
S = 10**14
PI = 314159265358979
assert F(PI, S) < 16*lo-4*b < 16*hi-4*a < F(PI+1, S)

@lru_cache(None)
def cos_upper(t):
    # t in turns. Reduce to [0,pi]. x/S is low by <2/S.
    t = min(t % 1, (-t) % 1)
    x = int(2*t*PI)
    # Upper expansion through degree 26, round each signed term up.
    v = sum(-((-(-1)**j * x**(2*j)*S)//(S**(2*j)*factorial(2*j)))
            for j in range(14))
    # Degree 27 has the same polynomial, Lagrange error <= pi^28/28!
    assert 22**28*S < 7**28*factorial(28)
    return min(S, v+3)

def mask_check(p,q,D,depth,cap):
    # Enumerate the p-adic preimages on the circle. The discarded
    # branches have a certified upper bound below cap even if all
    # remaining factors were equal to one.
    counts = Counter(abs(i-j) for i in D for j in D)
    visited = [0]*depth
    def walk(t,prod,j):
        for v in range(int(j==0),p):
            u = ((q*t+v)/p) % 1
            visited[j] += 1
            w = sum(n*cos_upper(d*u) for d,n in counts.items())
            assert w >= 0
            new = prod*F(w,S*len(D)**2)
            if new >= cap**2:
                assert j+1 < depth, (D,u,new)
                walk(u,new,j+1)
    walk(F(0), F(1), 0)
    return visited

def log_bounds(x):
    x = F(x)
    assert x >= 1
    z = (x-1)/(x+1)
    n = 180
    a = 2*sum(z**(2*j+1)/(2*j+1) for j in range(n))
    return a,a+2*z**(2*n+1)/((2*n+1)*(1-z*z))

def constants():
    cases = [
        ('H2-C',27,16,[d for d in range(16) if d%4!=3],6,'0.4536','0.454','6.3','0.3'),
        ('H1',27,16,[4,6,9],6,'0.8634','0.8635','6.3','0.073'),
        ('4/3',4,3,[0,1],6,'0.6785','0.679','4.85','0.195'),
        ('9/8',9,8,[0,1],1,'0.9398','0.94','19','0.02')]
    for tag,p,q,D,l,u,b,R,eta in cases:
        u,b,R,eta=map(F,(u,b,R,eta))
        assert p**(R.numerator-R.denominator)>q**R.numerator
        visits=mask_check(p,q,D,l,u)
        J=128
        assert u+4*max(D)*l*F(q,p)**(J+1) < b
        A=(1-eta)/log_bounds(R)[1]
        gap=A*log_bounds(1/b)[0]-eta
        assert gap>F(1,4000)
        if tag=='H2-C':
            assert A*log_bounds(F(8,7))[0]/2-eta/16>F(1,4000)
        print(tag,'nodes',visits,'gap >',int(gap*10**7)/10**7)
    assert log_bounds(F(27,16))[0]-F(3,20)*log_bounds(27)[1]>F(288,10000)
    assert log_bounds(16)[0]-F(3,20)*log_bounds(27)[1]-F(11,5)>F(1,20)
    assert log_bounds(16)[0]-log_bounds(F(27,16))[1]>F(11,5)
    assert log_bounds(F(16,3))[1]<F(11,5)
    assert log_bounds(F(4,3))[1]<F(29,100)

def centered(n,M):
    return (n+M//2)%M-M//2

def block_test(p,q,g,H,m):
    # The lemma needs only q^L>gH, (P+q)H^2<lambda^B,
    # and lambda^(U-L)>H*q^L. Check short windows directly.
    P=abs(p)
    B=1
    while P**B <= q**B*(P+q)*H**2: B+=1
    L=1
    while q**L <= g*H: L+=1
    root=g*pow(p,-m,q**m)%(q**m)
    xx=[0]
    for i in range(1,m+1):
        xx.append(centered(root,q**i))
        root=(root*p)%(q**m)
    tested=0
    while True:
        U=L+B
        while P**(U-L)<=H*q**U: U+=1
        if U>m: break
        for i in range(L,U-B+1):
            if all(abs(centered(h*xx[i],q**i))*P**B>=q**(B+i)
                   for h in range(1,H+1)):
                words=set()
                for h in range(H+1):
                    arr=[centered(h*xx[k],q**k) for k in range(i,i+B+1)]
                    word=tuple((p*arr[j]-arr[j+1])//q**(i+j) for j in range(B))
                    assert word not in words
                    words.add(word)
                tested+=1
                break
        else:
            raise AssertionError('No separating block')
        L=U+1
    assert tested
    print('blocks',p,q,g,H,m,'B',B,'checked',tested)

def orbit(y,m,shift=0):
    digits=[]
    for _ in range(m):
        z=shift+(27*(y-shift)+15)//16
        digits.append(16*z-27*y)
        y=z
    return digits

def rank_mod(d,r):
    # A nonzero minor mod 1000003 certifies the same minor over Q.
    p=1000003
    basis={}
    for j in range(len(d)-r):
        row=d[j:j+r+1]
        for k in sorted(basis):
            if row[k]:
                row=[(a-row[k]*b)%p for a,b in zip(row,basis[k])]
        k=next((i for i,x in enumerate(row) if x%p),None)
        if k is not None:
            inv=pow(row[k],-1,p)
            basis[k]=[(x*inv)%p for x in row]
        if len(basis)==r+1: break
    return len(basis)

def rank_tests():
    assert all(1000003%j for j in range(2,1001))
    for y,m,shift in [(4,1000,0),(4,1000,4),(49670421706,93,0),
                      (1267509861672020703253,29,0),(1,2000,0)]:
        d=orbit(y,m,shift)
        r=3*m//20
        k=rank_mod(d,r)
        if shift:
            assert set(d)=={-44} and k==1
        else:
            if m==93: assert all(v%4!=3 for v in d)
            if m==29: assert set(d)=={4,6,9}
            assert k==r+1
        print('rank certificate',y,m,shift,k,'/',r+1)

def phase_tests():
    # Integer conductor-shell identity by enumerating every lift, no FFT.
    for shift in (0,4):
        for j in range(1,5):
            T=4*16**(j-1)
            def alive(x,m):
                for _ in range(m):
                    if x%4==3: return 0
                    x=shift+(27*(x-shift)+15)//16
                return 1
            for x in range(T//4):
                vals=[alive(x+i*T//4,j) for i in range(4)]
                assert sum(vals)==3*alive(x,j-1)
            print('phase',shift,j,sum(alive(x,j) for x in range(1,5)))

if __name__=='__main__':
    constants()
    for data in [(27,16,1,257,3000),(-7,5,1,85,1200),(9,8,2,127,4000),
                 (4,3,1,101,1000),(7,4,4,64,1250)]:
        block_test(*data)
    rank_tests()
    phase_tests()
    print('PASS')

