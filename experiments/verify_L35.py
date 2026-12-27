"""L35 | additive tests and two finite certificates for the L34 binary branch.
Run Python 3.10+ without -O. No external dependencies, all tests exact.
"""
from fractions import Fraction
from itertools import product, combinations_with_replacement
from math import gcd

if not __debug__:
    raise RuntimeError("Run without -O.")
from bisect import bisect_left, bisect_right
from collections import Counter

def independent(weights, offset=0):
    # endpoints recorded by splitting at previous recursive level
    def visit(i, value):
        if i >= len(weights):
            yield value
        else:
            yield from visit(i+1, value)
            yield from visit(i+2, value+weights[i])
    return visit(0, offset)


def prefix_candidates(bits, n):
    """Return all t=6 mod 11 admitting n individual updates (4)."""
    assert 0 < bits <= 4*n and n >= 4
    M = 16**n
    K = (2**bits-6)//11
    c = n//2
    W = [16**j * pow(27, -j-2, M) % M for j in range(n)]
    C = (-6 * pow(11,-1,M)) % M
    # L1 uses bit c-1; L0 does not.
    L0 = sorted(v % M for v in independent(W[:c-1], C))
    L1 = sorted(v % M for v in independent(W[:c-2], C+W[c-1]))
    ans = []
    right_count = 0
    for bit, rs in ((0,independent(W[c+1:])), (1,independent(W[c+2:], W[c]))):
        for s in rs:
            right_count += 1
            lo = (-s) % M
            hi = lo+K
            for A in ((L0,) if bit else (L0,L1)):
                lower = bisect_left(A,lo)
                upper = bisect_right(A,hi)
                for i in range(lower,upper):
                    ans.append(6+11*(A[i]-lo))
                if hi >= M:
                    for i in range(bisect_right(A,hi-M)):
                        ans.append(6+11*(A[i]+M-lo))
    assert len(set(ans)) == len(ans)
    return sorted(ans), (len(L0),len(L1),right_count)


def walk(t,limit=500):
    w = ''
    while len(w)<limit:
        if t%16 == 0:
            t = 27*t//16
            w += '0'
        elif t%256 == 131:
            t = (729*t-11)//256
            w += '10'
        else:
            return w
    raise ArithmeticError("unfinished path")

def full_candidates(bits, n):
    """Independent enumeration of n occupied positions, ending at a tile boundary."""
    M = 11 * 16**n
    H = 2**bits
    assert H < M and gcd(M,27)==1
    inv = pow(27,-1,M)
    short, long, inc = (16*inv)%M, (256*inv**2)%M, (11*inv**2)%M

    def back(k,r):
        if k==0:
            yield r
            return
        yield from back(k-1,(short*r)%M)
        if k>=2:
            yield from back(k-2,(long*r+inc)%M)
    ans = []
    mid=n//2
    for m in (mid,mid+1):
        # The first tile boundary at or after mid. In case mid+1 the
        # prefix necessarily ends in a long tile (its inverse at 0 is inc).
        A=sorted(back(m,0) if m==mid else back(m-2,inc))
        factor=pow(short,m,M)
        for b in back(n-m,6):
            low=(-factor*b)%M
            high=low+H
            for i in range(bisect_left(A,low),bisect_right(A,high)):
                ans.append(A[i]-low)
            if high>=M:
                for i in range(bisect_right(A,high-M)):
                    ans.append(A[i]+M-low)
    assert len(set(ans))==len(ans)
    return sorted(ans)

def word_state(word):
    # Generic start t mod 11 * 16^k for a no-11 word.
    n=len(word)
    q=16**n
    t=sum(11*16**i*pow(27,-i-2,q) for i,e in enumerate(word) if e)%q
    return t+q*((6-t)*pow(q,-1,11)%11)


def lifted_example(N):
    """16 versus 16 with the same sum and opposite first digits,
    each tuple member surviving at least N positions on full tiles."""
    words=[[] for _ in range(32)]
    x=0
    for j in range(N+1):
        d=(16,-11,5)[j] if j<3 else (27*x+8)%16-8
        assert (27*x-d)%16==0
        x=(27*x-d)//16
        start=0 if d>=0 else 16
        avail=[i for i in range(start,start+16) if not words[i] or not words[i][-1]]
        assert len(avail)>=abs(d)
        selected=set(avail[:abs(d)])
        for i,row in enumerate(words):
            row.append(int(i in selected))
    ts=[word_state(row) for row in words]
    gap=sum(ts[:16])-sum(ts[16:])
    assert gap%(11*16**(N+1))==0
    ts[16 if gap>=0 else 0]+=abs(gap)
    assert sum(ts[:16])==sum(ts[16:])
    for i,(t,row) in enumerate(zip(ts,words)):
        assert t>0 and t%11==6 and row[0]==int(i<16)
        s=27*t
        for d in row:
            assert (27*s-11*d)%16==0
            s=(27*s-11*d)//16
        assert walk(t,3*N+100).startswith("".join(map(str,row[:N])))


def bsums_test():
    tests=0
    # Check the sign-run inequality on small integer polynomials Q.
    for q in product(range(-2,3),repeat=7):
        if sum(q)!=0 or not any(q):
            continue
        p=tuple(16*a-27*b for a,b in zip((0,)+q,q+(0,)))
        h=sum(max(c,0) for c in p)
        assert h>=43 and ((h==43) == (q.count(1)==q.count(-1)==1 and q.count(0)==5))
        tests+=1
    assert 15*27<11*43 and 17*27<11*43 and 18*27>11*43
    assert Fraction(1,27)/(1-Fraction(16,27)**2)==Fraction(27,473)
    # Check every allowable 8-bit word. Choose t large enough that its
    # real error is tiny compared with the rational grid for this window.
    for w in product(range(2),repeat=8):
        if any(i and j for i,j in zip(w,w[1:])):
            continue
        t=word_state(w)+11*16**8
        S=[27*t]
        for e in w:
            v=27*S[-1]-11*e
            assert v%16==0
            S.append(v//16)
        for i,j in product(range(8),repeat=2):
            assert 16*S[i+1]+27*S[j]-27*S[i]-16*S[j+1]==11*(w[j]-w[i])
        # All size-5 sums, including repeated time indices.
        G=[27**i*16**(8-i) for i in range(9)]
        order=sorted((sum(G[i] for i in sel),sum(S[i] for i in sel))
                     for sel in combinations_with_replacement(range(9),5))
        assert all(x<u and y<v for (x,y),(u,v) in zip(order,order[1:]))
    for n in (1,2,3,8,25,56,128,256):
        lifted_example(n)
    print("polynomial checks",tests,"| sign/order on all 8-bit words | 16+16 examples OK")


def main():
    bsums_test()
    # Compare both algorithms with literal scanning in small boxes.
    for bits,n in ((10,4),(13,5),(17,6),(19,8)):
        starts=range(6,2**bits+1,11)
        direct=[t for t in starts if len(walk(t))>=n]
        sample,_=prefix_candidates(bits,n)
        assert [t for t in sample if len(walk(t))>=n]==direct
        assert full_candidates(bits,n)==[t for t in direct if walk(t)[n-1]=='0']
    print("small boxes OK")
    n=56
    A,stats=prefix_candidates(192,n)
    hist=Counter(len(walk(t)) for t in A)
    assert stats==(514229,317811,832040)
    assert hist=={55:4,56:4}
    B=full_candidates(192,n)
    assert B==[t for t in A if len(walk(t))>=n and walk(t)[n-1]=='0']
    assert not full_candidates(192,n+1)  # also rule out a crossing final tile
    assert min(B)==1284557936532994956953466670966361158878487293817699701635
    print("half lists",stats,"| bitwise candidates",len(A),"| full lengths",hist)
    for t in B:
        w=walk(t)
        assert len(w)==56 and t%11==6
        s=27*t
        for d in w:
            assert s%16==int(d)
            s=(27*s-11*int(d))//16
        assert s%27==0 and s//27%16!=0 and s//27%256!=131
        # Replay original y,z H1 steps, from the two integer start values.
        y,z=(161*t-9)//11,(183*t-9)//11
        p=0
        while p<len(w):
            L,R=("R","R") if w[p]=="0" else ("QP","PQ")
            for l,r in zip(L,R):
                dy,dz=(-27*y)%16,(-27*z)%16
                digits={"P":4,"Q":6,"R":9}
                assert (dy,dz)==(digits[l],digits[r])
                y,z=(27*y+dy)//16,(27*z+dz)//16
            p+=len(L)
        assert (11*y+9,11*z+9)==(161*(s//27),183*(s//27))
        print("record",t,w,"next t mod 256",s//27%256)
    print("PASS | maximum complete length 56 at 4 starts, no 57 or longer")


if __name__=="__main__":
    main()
