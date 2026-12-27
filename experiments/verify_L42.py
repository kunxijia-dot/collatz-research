"""L42. Exact checks and constructions. Python 3.10+, no libraries required."""
from bisect import bisect_left
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, permutations, combinations_with_replacement
from math import comb

assert __debug__, "Run without -O"
D = (4, 6, 9)
U = (-2, 0, 3)
lam = F(27, 16)
mod_lam = 27 * pow(16, -1, 55) % 55

def word(s):
    return tuple(map(int, s))

def A(w):
    a = 0
    for i, d in enumerate(w):
        a = 27*a + (16**i)*d
    return a

def seed(w):
    return (-A(w)*pow(27, -len(w), 16**len(w))) % (16**len(w))

def orbit(y,n):
    d, states = [], [y]
    for _ in range(n):
        z = (27*y+15)//16
        d.append(16*z-27*y)
        states.append(z)
        y = z
    return states, tuple(d)

def dot(v,x):
    return sum(a*b for a,b in zip(v,x))

def filters():
    for size in range(1,6):
        counts = Counter(map(sum, combinations_with_replacement(D,size)))
        assert (max(counts.values())==1) == (size<=4)
    for v,base,pairs,ratio in [
        ((-1,1,1,1,-1),"4464",[("446","644"),("44646646","46666444")],F(15167,65536)),
        ((-1,0,1,0,1,1,-1),"469946",[("4699","6994"),("469946694","966644499")],F(9209447,16777216))]:
        assert sum(t*lam**j for j,t in enumerate(v))==ratio
        for perm in permutations(D):
            sub=dict(zip(D,perm))
            for u,w in pairs:
                assert (u+base).startswith(base)
                d=tuple(sub[i] for i in word(u+base))
                e=tuple(sub[i] for i in word(w))
                assert tuple(dot(v,d[j:]) for j in range(len(u)))==e
                y=seed(d)
                X,dx=orbit(y,len(d))
                z=dot(v,X)
                Z,dz=orbit(z,len(u))
                assert dx==d and dz==e and 0<z<y
                assert all(dot(v,X[j:])==Z[j] for j in range(len(Z)))
                if perm==D and u=="469946694":
                    print("three-letter:",y,z,"next",orbit(y,len(d)+1)[1][-1],orbit(z,len(u)+1)[1][-1])
    print("two filters, four loops, all six permutations OK")

def dual():
    assert A((3,-2,-2,3))==159*215 and A((-2,3,3,-2))==38*215
    assert (-2365*pow(27,-4,16**4))%16**4==33267
    t=296828371443
    y,z=(159*t-6)//11,(38*t-6)//11
    assert 11*y+6==159*t and 11*z+6==38*t
    x,d=orbit(y,10)
    w,e=orbit(z,10)
    assert d[:9]==word("944969449") and e[:9]==word("499464994")
    for j in (0,4,5,9):
        assert (11*x[j]+6)*38==(11*w[j]+6)*159
    print("dual:", y,z,"next",d[-1],e[-1])

def short_rewrites():
    rows=[(4,6,"49499664"), (4,9,"4994"), (6,4,"496499499"),
          (6,9,"49499664"),(9,4,"494969944"), (9,6,"49694464")]
    for base,mark,s in rows:
        u=tuple(x-6 for x in word(s))
        h=mark-base
        r=F(27*A(u),h*16**len(u))
        assert 0<r<1 and (base*sum(u)-6*h)%11==0
        assert abs(h)!=5 or A(u)%5==0
        assert base%3==0 if abs(h)==3 else True
        L=len(u)
        # Marker positions L and 2L. The output is two full copies.
        d=tuple(mark if j in (L,2*L) else base for j in range(3*L))
        y=seed(d)
        z=check_conversion(y,d,base,h,u)
        assert orbit(z,2*L)[1]==word(s+s)
        print("sparse",base,mark,s,A(u),str(r))

def check_conversion(y,d,base,h,u):
    L=len(u)
    X,dx=orbit(y,len(d))
    assert dx==d
    Y=[11*x+base for x in X]
    zs=[]
    for k in range(len(d)-L+1):
        raw=sum(c*Y[k+L-i] for i,c in enumerate(u))
        z,r=divmod(raw-6*h,11*h)
        assert r==0
        zs.append(z)
    Z,dz=orbit(zs[0],len(zs)-1)
    assert Z==zs and set(dz)<=set(D) and 0<Z[0]<y
    return Z[0]

def return_counts():
    # Exact numerator coordinates, common denominator 27**10.
    p,q=27**10,16**10
    events=defaultdict(int)
    first=[]
    for w in product(U,repeat=10):
        c=16*A(w)
        left=max(-2*p,-2*q-c)
        right=min(2*p,2*q-c)
        if left<right:
            events[left]+=1
            events[right]-=1
        if -2*q<=-2*p+c<=2*q:
            first.append(w)
    events[-2*p]+=0
    events[2*p]+=0
    total=0
    minimum=3**10
    for t in sorted(events):
        if t==2*p:
            break
        total+=events[t]
        minimum=min(minimum,total)
    assert minimum==108 and len(first)>=minimum
    print("10-step min returns",minimum,"from -2",len(first))
    return first[:108]

def cover17(sign):
    # Scaled integer endpoints have denominator 2*27**n.
    S={0:[(1,2)] if sign==1 else [(-2,-1)]}
    scale=2
    counts=[]
    for n in range(1,18):
        T=defaultdict(list)
        c=pow(mod_lam,n-1,55)
        for k,spans in S.items():
            for u in U:
                delta=scale*u
                T[(k+c*u)%55].extend((16*(l-delta),16*(r-delta)) for l,r in spans)
        scale*=27
        S={}
        for key,spans in T.items():
            out=[]
            for l,r in sorted(spans):
                if out and l<=out[-1][1]:
                    if r>out[-1][1]:
                        out[-1]=(out[-1][0],r)
                else:
                    out.append((l,r))
            S[key]=out
        counts.append(sum(any(l<=-2*scale and r>=2*scale for l,r in spans) for spans in S.values()))
    assert counts[-1]==55
    print("17-step cover",sign,"last three",counts[-3:])

def meet_in_middle():
    # Independent of interval merging. Finish a known 11-digit opening with 8+9 digits.
    first=return_counts()
    tails=defaultdict(list)
    for w in product(U,repeat=9):
        val=A(w)
        tails[val%55].append((val,w))
    for w in tails.values():
        w.sort()
    R=28
    # base 6, mark 9. x_R == 3 mod 11 and 0 mod 5.
    target=next(x for x in range(55) if x%11==3 and x%5==0)
    target=target*pow(16,R-1,55)%55
    p,q=27**9,16**19
    zlo,zhi=16**(R-1)//2,16**(R-1)
    d=tuple(9 if j in (R,2*R) else 6 for j in range(3*R))
    y=seed(d)
    ws,zs,coeff=set(),set(),set()
    for h in first:
        prefix=(-2,)+h
        for mid in product(U,repeat=8):
            front=p*A(prefix+mid)
            key=(target-front)*pow(q,-1,55)%55
            choices=tails[key]
            i=bisect_left(choices,((zlo-front+q-1)//q,()))
            if i<len(choices) and front+q*choices[i][0]<=zhi:
                u=prefix+mid+choices[i][1]
                break
        else:
            raise AssertionError("missing suffix")
        val=A(u)
        assert zlo<=val<=zhi and val%55==target and val%4==2
        z=check_conversion(y,d,6,3,u)
        assert orbit(z,2*R)[1]==tuple(x+6 for x in u)*2
        ws.add(u);zs.add(z);coeff.add(val)
    assert len(ws)==len(zs)==len(coeff)==108
    assert max(coeff)<=2*min(coeff)
    print("source",y)
    print("distinct smaller seeds",len(zs),"range",min(zs),max(zs))
    print("sample word",''.join(str(i+6) for i in min(ws)))

def bits():
    # No orbit assumption. Enumerate sets of residues from all pairs of words.
    diff=set(x-y for x in D for y in D)
    for n in range(1,6):
        M=16**n
        R={seed(w) for w in product(tuple(diff),repeat=n)}
        assert len(R)==7**n
        a=1
        nums=[0]*4
        for i in range(M//4):
            for r in range(4):
                if ((a<<r)%M) in R:
                    nums[r]+=1
            a=a*27%M
            if i+1<M//4:
                assert a!=1
        assert a==1 and nums==[2*7**(n-1)]*2+[0,0]
        print("bit tests",n,nums)

def pascal():
    for n in range(1,8):
        for d in product(D,repeat=n):
            X,_=orbit(seed(d),n)
            dif=lambda x,k:sum((-1)**(k-i)*comb(k,i)*x[i] for i in range(k+1))
            assert 11**n*X[0]+sum(16**k*11**(n-k-1)*dif(d,k) for k in range(n))==16**n*dif(X,n)
            for i in range(n):
                for v in D:
                    assert 16*(11*X[i+1]+v)==27*(11*X[i]+v)+11*(d[i]-v)
            for i in range(n-1):
                a=X[i+1]-X[i]
                b=X[i+2]-X[i+1]
                assert 16*b-27*a==d[i+1]-d[i]
                assert abs(16*b-27*a)<=5
    print("Pascal, three axes and increments: 3279 words")

def pair(V,W,d=D):
    from itertools import product
    def edges(v):
        out={}
        for t in product(d,repeat=len(v)-1):
            adj=[]
            for digit in d:
                block=t+(digit,)
                e=sum(i*j for i,j in zip(v,block))
                if e in d:adj.append((block[1:],e))
            out[t]=adj
        return out
    B=edges(W)
    g={}
    for s,es in edges(V).items():
        for j,e in es:
            for v in product(d,repeat=len(W)-2):
                t=(e,)+v
                for q,f in B[t]:
                    g.setdefault((s,t),[]).append((j,q))
    n=len(g)
    edges0=sum(map(len,g.values()))
    while True:
        targets={w for E in g.values() for w in E}
        keep={w for w,E in g.items() if w in targets and E}
        if len(keep)==len(g):break
        g={w:[k for k in g[w] if k in keep] for w in keep}
    return n,edges0,g
p4=(-1,1,1,1,-1)
p6=(-1,0,1,0,1,1,-1)
def no_double():
    for v in (p4,p6):
        for w in (p4,p6):
            n,m,g=pair(v,w)
            assert all(len(e)==1 for e in g.values())
            assert len(g)==({(5,5):27,(7,7):81}.get((len(v),len(w)),3))
            unseen=set(g)
            cycles=Counter()
            while unseen:
                a=next(iter(unseen))
                c=a
                j=0
                while c in unseen:
                    j+=1
                    unseen.remove(c)
                    c=g[c][0]
                assert c==a
                cycles[j]+=1
            print("two filters",len(v)-1,len(w)-1,n,m,len(g),sorted(cycles.items()))

def two_block_steps():
    # For a background b, C(w) denotes A(w-b). Check two independent rules.
    W = ('4'*20+'9', '6'*17+'4994', '494996646466469994644')
    assert list(map(len,W))==[21]*3
    B = (4,6,6)
    C = [A(tuple(d-b for d in word(w))) for w,b in zip(W,B)]
    K = 41362511971118321371
    assert C == [5*16**20,8170*16**17,8170*K]
    assert K%2 and K%3
    slopes = (F(817,2048), F(K,16**17))
    assert slopes[0]*slopes[1]*lam**5 < 1 < slopes[0]*slopes[1]*lam**6
    for i,r in enumerate(slopes):
        b,c = B[i:i+2]
        assert 0<r<1 and r*C[i]==C[i+1]
        assert (b*r.numerator-c*r.denominator)%11==0
        assert 16**21%r.denominator==0 and C[i]%r.denominator==0
    def convert(y,i):
        r=slopes[i]
        z=(r*(11*y+B[i])-B[i+1])/11
        assert z.denominator==1 and 0<z<y
        return int(z)
    count=0
    for N in range(1,6):
        for pattern in product((0,1),repeat=N):
            if 1 not in pattern:continue
            words=[word(''.join(w if t else str(b) for t in pattern)) for b,w in zip(B,W)]
            edges=[0]
            for t in pattern: edges.append(edges[-1]+(21 if t else 1))
            for first in (0,1):
                # Starting at layer 1 uses its own least positive seed, not layer 0.
                # An infinite concatenation supplies the next background digits.
                # Include 20 more in the finite input so the final boundary is integral.
                y=seed(words[first]+(B[first],)*20)
                S,d=orbit(y,edges[-1])
                assert d==words[first]
                for i in range(first,2):
                    z=convert(y,i)
                    Z,e=orbit(z,edges[-1])
                    assert e==words[i+1]
                    for j in edges: assert convert(S[j],i)==Z[j]
                    S,y=Z,z
                count+=1
    assert count==114
    print("two strict reductions, including direct middle inputs:",count,"finite checks")

if __name__=="__main__":
    two_block_steps()
    no_double()
    filters()
    dual()
    short_rewrites()
    bits()
    pascal()
    cover17(1)
    cover17(-1)
    meet_in_middle()
    print("All finite checks passed. No infinite integer orbit assumed or found.")
