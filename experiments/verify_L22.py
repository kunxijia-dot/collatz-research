"""L22 and L23. Python 3.9+, standard library. Integer/rational constants.
Use without -O. Decimal output is for orientation only.
"""
from collections import Counter
from fractions import Fraction as F
from math import gcd
from itertools import product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Do not disable assertions.")

CASES = [
    ("H1",27,16,(0,2,5),26,80,"0.39598"),
    ("H2-C",27,16,tuple(d for d in range(16) if d%4!=3),8,80,"0.89580"),
    ("4/3",4,3,(0,1),10,47,"0.62998"),
    ("9/8",9,8,(0,1),74,700,"0.33332")
]

def small_log(x):
    # Outward grid: scale down to [1,2] before calling.
    assert 1<=x<=2
    z=(x-1)/(x+1)
    n=28
    a=2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
    return a,a+2*z**(2*n+1)/((2*n+1)*(1-z*z))

@lru_cache(None)
def logs(x):
    x=F(x)
    assert x>=1
    j=x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**j: j-=1
    scale=10**24
    z=x/2**j
    lo,hi=small_log(F(2))
    u=small_log(F(int(z*scale),scale))[0]
    # ceil by integer floor arithmetic, also valid at an exact grid point
    top=-((-z.numerator*scale)//z.denominator)
    v=small_log(F(top,scale))[1]
    a=j*lo+u
    b=j*hi+v
    return F(int(a*scale),scale),F(int(b*scale)+1,scale)

def coefficients(D,t):
    assert t>=2 and t%2==0
    # Fourier coefficients of k^t |phi|^t.
    a=Counter({0:1})
    for i in range(t):
        b=Counter()
        for j,w in a.items():
            for v in D:
                b[j+(-1 if i%2 else 1)*v]+=w
        a=b
    assert sum(a.values())==len(D)**t
    assert all(a[-u]==v for u,v in a.items())
    return a

def moment(p,q,D,t,r=64):
    # Positive Fourier transfer with no floating point or truncation.
    w=coefficients(D,t)
    a={0:1}
    for _ in range(r):
        b=Counter()
        for i,u in a.items():
            for j,v in w.items():
                if (i+j)%p==0:
                    b[q*((i+j)//p)]+=abs(p)*u*v
        a=b
        assert all(a[-u]==v for u,v in a.items())
    return F(sum(a.values()),len(D)**(r*t))

def certify(name,p,q,D,t,G,beta):
    assert gcd(p,q)==1 and p>q>1 and t>=8
    k=len(D)
    assert gcd(*D)==1 and len(set(v%q for v in D))==k
    plo,phi=logs(p)
    qlo,qhi=logs(q)
    llo=logs(F(p,q))[0]
    alpha=logs(k)[1]/qlo
    upper_Y=logs(F(q,k))[1]/qlo
    lower_Y=1-alpha
    # C_j = (log p * C_{j-1}+1)/log(p/q), C_0=1/log q
    C=1/qlo
    for _ in range(2):
        C=(phi*C+1)/llo
    packing=qhi*(C+1/plo)
    assert packing<G
    r=64
    rates=[logs(moment(p,q,D,u,r))[1]/r for u in (2,4,t)]
    assert moment(p,q,D,2,1)==F(p,k)
    theta=upper_Y/2+(F(1,2)-F(4,t))*rates[0]/plo+F(2,t)*(rates[1]/plo+rates[2]/llo)
    saving=(lower_Y-theta)/(G-1)
    exponent=alpha-saving
    assert 0<saving and exponent<F(beta)
    # Independent integer event-counting version for small block lengths.
    for u in (2,4):
        for length in (1,2,3):
            if k**(length*u//2)>100000:continue
            m=p**length
            S=Counter(sum(d*q**i*p**(length-1-i) for i,d in enumerate(word))%m
                      for word in product(D,repeat=length))
            if u==4:
                z=Counter()
                for i,a in S.items():
                    for j,b in S.items(): z[(i+j)%m]+=a*b
                S=z
            assert moment(p,q,D,u,length)==F(m*sum(v*v for v in S.values()),k**(length*u))
    print(name,"packing < %.8f theta < %.10f saving > %.10f exponent < %.10f"%
          (float(packing)+1e-8,float(theta)+1e-10,float(saving)-1e-10,float(exponent)+1e-10))

def labeled_test(p,q,g,H,rounds):
    P=abs(p)
    assert P>q and gcd(P,q)==1
    a=c=B=1
    while q**a<=g*H:a+=1
    while P**c<=g*H:c+=1
    while P**B<=(P+q)*H*q**B:B+=1
    L=a+1
    pairs=[]
    for _ in range(rounds):
        d=0
        while P**d<q**(L+d):d+=1
        U=L+B+d
        pairs.append((L,U))
        L=U
    m=L+c-1
    def x(i):
        return F((g*pow(p,-(m-i+1),q**i))%(q**i),q**i)
    assert len({h*x(a)%1 for h in range(H+1)})==H+1
    assert len({h*g%P**c for h in range(H+1)})==H+1
    def code(i,n,h):
        # Label after unrolling n backward steps.
        z=p**n*((h*x(i))%1)-q**n*((h*x(i+n))%1)
        assert z.denominator==1
        return int(z)%P**n
    assert len({code(m-c+1,c,h) for h in range(H+1)})==H+1
    for L,U in pairs:
        for i in range(L,U-B+1):
            u=x(i)
            if all(min(h*u%1,(-h*u)%1)*P**B>=q**B for h in range(1,H+1)):
                assert len({code(i,B,h) for h in range(H+1)})==H+1
                break
        else:raise AssertionError("separation failed")
    print("labels OK",p,q,g,H,"depth",m,"block length",B)

def pair_test(p,q,D,m,a):
    # All split pairs vs. actual positive starts, including an endpoint.
    assert 0<a<m
    Q=q**m
    chunk=q**a
    s=q**(m-a)
    k=len(D)
    low=[(-sum(d*q**j*pow(p,-j-1,Q) for j,d in enumerate(w)))%Q
         for w in product(D,repeat=a)]
    high=[sum(d*q**j*pow(p,-a-j-1,s) for j,d in enumerate(w))%s
          for w in product(D,repeat=m-a)]
    vals=sorted((v%chunk)+chunk*((v//chunk-u)%s) for v in low for u in high)
    ref=[]
    for n in range(Q):
        z=n
        for _ in range(m):
            d=(-p*z)%q
            if d not in D:break
            z=(p*z+d)//q
        else:ref.append(n)
    assert vals==ref and len(vals)==k**m
    print('pairs OK',p,q,m,a,len(vals))

def z_constants():
    b=F(3,2)
    w=F(2013,2000)
    low=[F(1),1/b,1/b**2]
    for j in range(3,8):
        low.append(low[j-1]/b+low[j-3]/b**3)
    u=min(low)*(1-3/b**8)
    assert min(low)==F(4,9) and u>F(39,100)
    # cos(pi/5)=(1+sqrt(5))/4 < 81/100
    assert (4*F(81,100)-1)**2>5
    loss=F(39,100)*2/b**3*F(19,100)
    tail=sum((w**i-1)*(F(1,3) if i<=2 else F(1,27)) for i in range(1,8))
    tail+=(w/b)**8/(1-w/b)-(1/b)**8/(1-1/b)
    cost=w**3*(1+tail)-1
    assert cost<F(41,1000)<F(43,1000)<loss and w<b
    assert logs(3)[1]<3*logs(b)[0]
    assert logs(1+4/w**500)[1]<F(36,100)*logs(b)[0]
    assert logs(b)[1]<F(59,100)*logs(2)[0]
    assert F(5,100)/(2*3**1000-1)>F(1,10**480)
    print("Z constants OK",float(u),float(loss),float(cost))

def z_words(p,q,n):
    # Compare beta cylinders directly against the renewal language.
    assert gcd(p,q)==1 and q<p<q*q
    beta=F(p,q)
    expansion=[]
    z=F(1)
    tiles=[]
    for j in range(n):
        z*=beta
        digit=int(z)
        z-=digit
        for d in range(digit):tiles.append(tuple(expansion)+(d,))
        expansion.append(digit)
    complete=[{()}]+[set() for _ in range(n)]
    cylinders={():F(1)}
    for m in range(1,n+1):
        for t in tiles:
            if len(t)<=m:
                for v in complete[m-len(t)]:complete[m].add(v+t)
        nxt={}
        for v,right in cylinders.items():
            for a in range(p//q+1):
                length=beta*right-a
                if length>0:nxt[v+(a,)]=min(length,F(1))
        cylinders=nxt
        language=[v+tuple(expansion[:j]) for j in range(m+1) for v in complete[m-j]]
        assert len(language)==len(cylinders) and set(language)==set(cylinders)
        M=q**m
        residues=set()
        for v in language:
            y=0
            for d in reversed(v):y=(q*y-d)*pow(p,-1,M)%M
            residues.add(y)
        assert len(residues)==len(language)
    print("Z language OK",p,q,n,len(cylinders))

if __name__=="__main__":
    for row in CASES:certify(*row)
    for case in [(27,16,1,257,2),(4,3,1,63,2),(-7,5,10,65,2),(9,8,2,64,2)]:
        labeled_test(*case)
    pair_test(27,16,(4,6,9),5,2)
    pair_test(27,16,CASES[1][3],4,2)
    pair_test(4,3,(0,1),9,5)
    pair_test(9,8,(0,1),6,4)
    z_constants()
    for params in [(3,2,22),(4,3,18),(7,3,10),(8,3,9)]:
        z_words(*params)
    print("PASS")

