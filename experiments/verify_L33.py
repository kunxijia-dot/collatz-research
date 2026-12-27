"""L33, Python 3.10+ standard library. Run python -B verify_L33.py.
The default full run calls pair_L33.ps1 in a fresh PowerShell 7.4+ shell.
--analysis-only skips the exhaustive pair certificate and is NOT a full test.
"""
from math import factorial
from pathlib import Path
import subprocess
import argparse

from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
@lru_cache(None)
def moments(t,n):
    # Nonnegative Fourier coefficients of 3^t |phi|^t
    w = Counter({0:1})
    for k in range(t):
        z = Counter()
        for u,c in w.items():
            for d in (0,2,5):
                z[u+(d if k%2 else -d)] += c
        w = z
    assert sum(w.values())==3**t
    a = {0:1}
    out = [F(1)]
    for j in range(n):
        z = Counter()
        for u,c in a.items():
            for v in range(-5*(t//2)+((-u+5*(t//2))%27),5*(t//2)+1,27):
                if w[v]:
                    z[16*((u+v)//27)] += 27*c*w[v]
        a=z
        out.append(F(sum(a.values()),3**(t*(j+1))))
    return out

def uniform(t,n):
    M=moments(t,n)
    D=F(16*t)*moments(t-2,1)[1]
    return M[n]+D*sum(F(16,27)**j*M[j-1]*M[n-j] for j in range(1,n+1))


def room(z,i,log_h,prec):
    # log_h = number of bits in the denominator cutoff H
    w=z>>(4*i-184) if 4*i>=184 else z<<(184-4*i)
    r0,r1=1<<184,w
    d0,d1=0,1
    while d1 < (1<<log_h):
        if r1 < (1<<(184-prec)): return False
        a,r=divmod(r0,r1)
        d0,d1=d1,d0+a*d1
        r0,r1=r1,r
    return True

def transition(lo,hi,s,B,t,extra):
    skips=[]
    mul=27**B
    for k in range(lo,hi):
        m=k+s
        mask=(1<<(4*m))-1
        i=s+1
        z=pow(27,-(m-i+1),mask+1)
        for j in range(t):
            while not room(z&((1<<(4*i))-1),i,4*s,4*s+extra):
                z=(z*27)&mask
                i+=1
            i+=B
            z=(z*mul)&mask
        skips.append(i-(s+1+t*B))
        assert i<=m
    assert max(skips)==29
    print(lo,hi,s,B,t,extra,max(skips),sum(skips)/len(skips),flush=True)


def mid():
    # k=m-20 and k=m-19, for 4096 <= k < 40000.
    first,last=4116,40018
    failures=[0]*((last-first)//2+1)
    for j in range(33):
        i=21+124*j
        q=1<<(4*i)
        z=pow(27,-(first-i+1),q)
        inv=(-pow(q,-1,729))%729
        for idx in range(len(failures)):
            if not room(z,i,80,92): failures[idx]+=1
            z=(z+((inv*z)%729)*q)//729
            assert 0<=z<q
        assert z==pow(27,-(last-i+3),q)
    print("Spacing failures per m:",dict(Counter(failures)))
    assert Counter(failures)==Counter({0:17819,1:133})
    assert max(failures)<=1


PI0 = F(3141592653589793,10**15)
SCALE = 10**12


def pi_bounds():
    def arctan_pair(m):
        s = sum(F((-1)**j,(2*j+1)*m**(2*j+1)) for j in range(16))
        return s, s+F(1,33*m**33)
    lo, hi = arctan_pair(5)
    l2, h2 = arctan_pair(239)
    assert PI0 < 16*lo-4*h2 < 16*hi-4*l2 < PI0+F(1,10**15)
    assert F(22,7)**28/factorial(28) < F(1,10**15)
    # Lipschitz error <= 1e-15 for pi, 1e-15 for converting to
    # a scaled angle, 1e-15 for Taylor. 28 roundoff terms < 60 each.
    assert sum(F(4**k,factorial(k)) for k in range(28)) < 60
    assert F(3+28*60,10**15)+F(1,SCALE) < F(3,SCALE)


def scaled_phase(u, q):
    # The angle x/L has absolute value < 22/7, L = 10^15.
    # j-th term error in units 1/L <= 1 + (4/j)*error[j-1] < 60.
    L = 10**15
    u = (u+q//2)%q-q//2
    x = (2*u*3141592653589793)//q
    assert 7*abs(x) < 22*L
    term, re, im = L, L, 0
    for j in range(1,28):
        term = (term*x)//(j*L)
        a = -term if j & 2 else term
        if j & 1:
            im += a
        else:
            re += a
    return (re*SCALE)//L, (im*SCALE)//L


def constants():
    # Direct rational upper bounds for the finite ranges.
    assert (F(1,2**74)-F(2**72,2**184)) > F(16,27)**99
    assert (F(1,2**92)-F(2**80,2**184)) > F(16,27)**124
    assert 21+33*124<=4116
    for t,n,upper in [(26,99,2250000),(32,124,34000)]:
        bound=uniform(t,n)
        assert bound<upper
        print("U",t,n,float(bound),"<",upper)
    # Infinite tail. Taking integer powers avoids rounded logarithms.
    assert 27**53>16**63 and 27**421>16**500 and 27**8>43*16**8
    L=F(1)
    # L here is the slope, I the intercept; initially L0=s+1.
    I=F(1)
    for j in range(2):
        L=F(63,10)*L+F(53,10)
        I=F(63,10)*I+10
    assert L+F(421,500)+I/500<81
    for t,v in [(2,9),(4,5)]:
        assert moments(t,1)[1]==v
        assert 1+F(16*t*27*16,11*v)<512
    x=F(109,100)
    ms=moments(26,64)
    assert ms[64] < x**64
    assert all(v<=2*x**j for j,v in enumerate(ms))
    assert 2+4*F(16*26*27*16,11) < 100000
    assert 5**26*(512*9)**9*(512*5)**2*(100000*x**9)**2 < 500**26
    # rho = (3/16) (16/3)^(1/2) 9^(.842*9/26) 5^(.842*2/26)
    #       times 1.09^(5.3*2/26)
    assert (F(3,16)**6500*9**(421*9)*5**(421*2)*
            x**5300 < F(19,20)**13000)
    low=F(2600-9,3**9)
    first=(4096-2600)*5*2250000*F(3,16)**18
    second=17952*5*34000*(F(3,16)**19+F(3,16)**20)
    tail=80*500*20*F(19,20)**500
    cap=F(2,3)*(low+first+second+tail)+F(1,3**10)
    assert all(u<F(1,3**9) for u in
               [5*2250000*F(3,16)**18,5*34000*F(3,16)**19,500*F(19,20)**500])
    assert cap < F(8874,100000) < F(89,1000)
    assert F(546,1000)*cap < F(485,10000)
    assert F(4936,10000)-F(485,10000) > F(445,1000)
    print("Block sums:",[float(x) for x in (low,first,second,tail)])
    print("T cap including terminal correction:",float(cap))


def small():
    # Enumerate all 3^8 possible first residues, then replay directly.
    q=16**8
    for ds in ((4,6,9),(-11,-9,-6)):
        words=[0]
        for i in range(8):
            words=[27*z+(d<<(4*i)) for z in words for d in ds]
        starts={(-z*pow(27,-8,q)-1)%q+1 for z in words}
        assert len(starts)==3**8
        lookup={(-d*pow(27,-1,16))%16:d for d in ds}
        survivors=[]
        for y in starts:
            x=y
            for i in range(48):
                if x%16 not in lookup:
                    assert i>=8
                    break
                x=(27*x+lookup[x%16])//16
            else:
                survivors.append(y)
        assert survivors==([] if ds[0]>0 else [1])
        print("Small-start survivors at depth 48",ds,survivors)
    # Smaller independent comparison of separation by differences.
    diff=(-5,-3,-2,0,2,3,5)
    ds={(-d*pow(27,-1,16))%16:d for d in diff}
    for l in [1,2,3]:
        words=[0]
        for j in range(l):
            words=[27*w+16**j*d for w in words for d in diff]
        for k in [l,l+1,l+19,l+200]:
            q=16**l
            inv=pow(27,-k,q)
            by_word={(-v*inv)%q for v in words}
            assert len(by_word)==7**l
            by_step=set()
            for u in range(q):
                x=u*27**(k-l)
                for j in range(l):
                    if x%16 not in ds:break
                    x=(27*x+ds[x%16])//16
                else:
                    by_step.add(u)
            assert by_step==by_word
    print("PASS difference bijection on small examples")


def phase():
    pi_bounds()
    a=19820173217
    q=16**9
    words=[0]
    for j in range(9):
        words=[27*w+(d<<(4*j)) for w in words for d in (4,6,9)]
    # The baseline word is 444444444. Its real projection is the
    # score of the control fixed point after subtracting 15 per digit.
    z=[scaled_phase(a*(words[0]-w),q) for w in words]
    x,y=map(sum,zip(*z))
    den=SCALE*len(z)
    assert F(x,den)-F(3,SCALE)>F(4936,10000)
    assert F(x,den)+F(3,SCALE)<F(4937,10000)
    assert F(x*x+y*y,den**2) < (F(546,1000)-F(6,SCALE))**2
    print("Control score and absolute factor (rounded):",x/den,((x*x+y*y)/den**2)**.5)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    p=argparse.ArgumentParser()
    p.add_argument('--analysis-only',action='store_true')
    p.add_argument('--workers',type=int,default=6)
    args=p.parse_args()
    small()
    phase()
    constants()
    transition(2600,4096,18,99,26,2)
    mid()
    if args.analysis_only:
        print("PARTIAL TEST. Exhaustive pair test omitted.")
        return
    script=Path(__file__).resolve().with_name('pair_L33.ps1')
    subprocess.run(['pwsh','-NoProfile','-NonInteractive','-File',str(script),
                    '-L','9','-From','9','-To','2599','-Workers',str(args.workers)],check=True)
    print("PASS L33 finite certificates; H1 remains open.")

if __name__ == '__main__':
    main()

