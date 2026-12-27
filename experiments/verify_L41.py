"""L41 finite checks. Python 3.10+ with assertions, no external packages."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import gcd, comb

assert __debug__, "Do not run with -O"
D = (4, 6, 9)
a = F(16, 27)
rng = Random(410027)

def little(word, base=16):
    v=0
    for digit in reversed(word):
        v=base*v+digit
    return v

def value(word):
    v=F(0)
    for digit in reversed(word):
        v=(16*v+digit)/27
    return v

def residue(word):
    n=len(word)
    M=16**n
    b=value(word)
    return -b.numerator*pow(b.denominator,-1,M)%M

def digits(y,n):
    return [(y>>(4*i))%16 for i in range(n)]

def T(B):
    return F(little(B),16**len(B)-1)

def U(B):
    return value(B)/(1-a**len(B))

def rot(B,k):
    i=k%len(B)
    return B[i:]+B[:i]

def split(word,h):
    # Cut immediately before the later digit in each failed comparison.
    ends=[0]+[j for j in range(h,len(word)) if word[j]!=word[j-h]]+[len(word)]
    return [(i,j,min(h,j-i)) for i,j in zip(ends,ends[1:])]

def pieces(word,offset=0):
    ans=[]
    i=offset
    while i<len(word):
        j=min(len(word),i+rng.randint(1,16))
        part=word[i:j]
        h=next(l for l in range(1,len(part)+1) if part[l:]==part[:-l])
        ans.append((i,j,h))
        i=j
    return ans

def check_piecewise(c,d,s):
    n=len(d)
    cc=pieces(c,s)
    dd=pieces(d,s)
    raw=little(c)+value(d)
    core=little(c[:s])+value(d[:s])-16**s*T(c[s:s+cc[0][2]])
    terms=[core]
    den=1
    for i,j,h in cc:
        B=c[i:i+h]
        if i!=s:
            terms.append(-16**i*T(B))
        terms.append(16**j*T(rot(B,j-i)))
        den*=16**h-1
    for i,j,h in dd:
        B=d[i:i+h]
        terms += [a**i*U(B), -a**j*U(rot(B,j-i))]
        den*=27**h-16**h
    assert sum(terms)==raw
    for term in terms:
        assert (term*den*27**n).denominator==1
    assert raw.numerator % 16**n==0 and raw.denominator%2==1
    return len(terms)

def coding_tests():
    cases=0
    for n in range(1,9):
        for d in product(D,repeat=n):
            y=residue(d)
            c=digits(y,n)
            assert c[0] in (4,14,5) and y==little(c)
            state=y
            for e in d:
                z=(27*state+15)//16
                assert 16*z-27*state==e
                state=z
            assert y+value(d)==a**n*state
            if n<=6:
                check_piecewise(c,d,max(1,n//3) if n>1 else 0)
            cases+=1
    for _ in range(250):
        n=rng.randint(24,160)
        d=[rng.choice(D) for _ in range(n)]
        y=residue(d)
        check_piecewise(digits(y,n),d,n//6)
    print("All allowed words through length 8:", cases)
    print("Full decompositions:",sum(3**j for j in range(1,7))+250)

def periodic_tests():
    count=0
    for h in range(1,6):
        for B in product(D,repeat=h):
            assert U(B).denominator>0
            assert F(4,11)<=U(B)<=F(9,11)
            assert (U(B)*(27**h-16**h)).denominator==1
            for j in range(1,2*h+3):
                assert value((B*(j//h+1))[:j])==U(B)-a**j*U(rot(B,j))
                count+=1
    n=0
    for h in (1,2,3):
        for B in product(range(16),repeat=h):
            s=5
            base=16**s
            r=(base*T(B)).numerator//(base*T(B)).denominator
            for u in {0,base-1,r-1,r,r+1}:
                if not 0<=u<base:
                    continue
                R=u-base*T(B)
                w=tuple(digits(u,s))+B+B
                assert (-1<=R<=0) == (w[h:]==w[:-h])
                if -1<=R<=0:
                    code=-R*(16**h-1)
                    assert code.denominator==1
                    assert w==tuple((digits(int(code),h)*len(w))[:len(w)])
                n+=1
    print("Rotated d-block tests:", count, "pure-period exceptions:", n)

def cuts_tests():
    checks=0
    for n in range(1,8):
        for w in product(D,repeat=n):
            for h in range(1,n+1):
                p=split(w,h)
                assert len(p)==1+sum(x!=z for x,z in zip(w,w[h:]))
                for i,j,b in p:
                    assert w[i+b:j]==w[i:j-b]
                checks+=1
    print("Shift cuts:",checks)

def constants():
    # ln bounds via the exact expansion of 2 arctanh((x-1)/(x+1)).
    def bounds(x,n=32):
        z=F(x-1,x+1)
        lo=sum(2*z**(2*k+1)/(2*k+1) for k in range(n))
        return lo,lo+2*z**(2*n+1)/((2*n+1)*(1-z*z))
    l2,u2=bounds(2)
    l3,u3=bounds(3)
    Qlo,Qhi,Phi=4*l2,4*u2,3*u3
    assert F(277,100)<Qlo<Qhi<F(278,100)
    assert 3*l3>F(329,100) and Phi<F(330,100)
    assert (Qhi+Phi)/4+F(1,100)-Qlo+4*2*Qhi/1000+4*Phi/1000<-1
    assert Qlo/10-Phi/1000>F(27,100)
    assert F(9,11)<1 and F(4,11)>F(2,11)
    assert 2*4*2<32
    for m in range(1,70):
        count=(4*m+1)**2*comb(1004*m+1,4*m)**2
        assert count<2**(90*m)
    print("Exact bounds and count checks passed")

def examples():
    for d,nzero in [(4,80),(6,60),(9,100)]:
        r=residue([d]*nzero)
        c=digits(r,nzero)
        assert r==little(c) and (11*r+d)%(16**nzero)==0
        print("constant", d, "length",nzero,"nonzero c",sum(bool(z) for z in c))
    for block in [(4,9,9),(4,6,6,6)]:
        r=-U(block)
        m=1
        while pow(16,m,r.denominator)!=1:
            m+=1
        assert gcd(r.denominator,16)==1 and -1<=r<=0
        assert (r*(16**m-1)).denominator==1
        print("negative rational",r,"period of c",m)
    # Check the high-complexity construction without storing very long strings.
    gaps=[]
    for b in range(1,120):
        j=1
        while 2**(j*j)<b+1:
            j+=1
        gaps.extend(2**b+t for t in range(1,j+1))
    assert all(x<z for x,z in zip(gaps,gaps[1:]))
    for k in range(1,7):
        w=sum((list(t) for t in product(D,repeat=k)),[])
        assert len(w)==k*3**k and len(w).bit_length()<=16**k
        assert len(set(tuple(w[j:j+k]) for j in range(len(w)-k+1)))==3**k
    print("Increasing gaps and full blocks through k=6 passed")

if __name__=="__main__":
    coding_tests()
    periodic_tests()
    cuts_tests()
    constants()
    examples()
    print("All finite checks passed. The interval theorem and the proof are not tested by enumeration.")
