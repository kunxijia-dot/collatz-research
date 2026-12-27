"""Finite checks for L27-L28, Python >=3.10, standard library only.
Run python -B verify_L27_L28.py with assertions enabled.
No asymptotic statement, threshold or originality claim is certified here.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import log, ceil


def seed(w, p=27, q=16):
    """Least positive representative and the integral numerator of the word."""
    a, b = 0, 1
    for d in w:
        a = p*a + b*d
        b *= q
    return (-a*pow(p, -len(w), b)) % b or b, a


def check_word(w, p=27, q=16):
    y, a = seed(w, p, q)
    curr = y
    for d in w:
        nxt = (p*curr + q-1)//q
        assert q*nxt-p*curr == d
        if (p, q) == (27, 16) and d in (4, 6, 9):
            x = 2*curr-1
            vals = []
            for _ in range(3):
                b = 3*x+1
                v = (b & -b).bit_length()-1
                vals.append(v)
                x = b >> v
            assert {4:[1,1,2], 6:[1,2,1], 9:[2,1,1]}[d] == vals
            assert 2*nxt-1 == x
        curr = nxt
    assert y*p**len(w) + a == q**len(w)*curr
    cut = len(w)//2
    a1, a2 = seed(w[:cut],p,q)[1], seed(w[cut:],p,q)[1]
    assert a == a1*p**(len(w)-cut) + a2*q**cut
    return y


def repeated(w,k,h):
    """All marked intervals and a concrete earlier source for each."""
    R = {}
    for j in range(len(w)-k+1):
        for i in range(j):
            if sum(x!=y for x,y in zip(w[i:i+k],w[j:j+k])) <= h:
                R[j] = i
                break
    return R


def audit_cover(w,k,h,t):
    """t is the rounding threshold in the overlap procedure."""
    n = len(w)
    R = repeated(w,k,h)
    u = {j+s for j in R for s in range(k)}
    good = n-k+1-len(R)
    if R:
        assert len(u) >= len(R)+k-1
        assert good >= n-len(u)
    if not h:
        assert good == len({w[i:i+k] for i in range(n-k+1)})
    ends = -1
    spans = []
    for j in R:
        if j >= ends:
            spans.append(j)
        elif len(spans)>=2 and j <= spans[-2]+k:
            spans[-1] = j
        else:
            spans.append(j)
        ends = j+k
    assert len(spans) <= 2*ceil(n/k)
    assert all(spans[i+2] >= spans[i]+k for i in range(len(spans)-2))
    assert u == {j+s for j in spans for s in range(k)}
    blocks = []
    raw = 0
    pos = 0

    def fresh(end):
        nonlocal raw, pos
        if end > pos:
            blocks.append(w[pos:end])
            raw += end-pos
            pos = end

    def copy(distance, length):
        nonlocal blocks, pos
        assert length <= distance <= pos
        left = pos-distance
        right = left+length
        assert w[pos:pos+length] == w[left:right]
        splits = {}
        loc = 0
        for b in blocks:
            for a in (left, right):
                if loc < a < loc+len(b):
                    splits.setdefault(b,set()).add(a-loc)
            loc += len(b)
        assert loc == pos
        new, add = [], []
        loc = 0
        for b in blocks:
            prev = 0
            for end in sorted(splits.get(b,set()))+[len(b)]:
                part = b[prev:end]
                new.append(part)
                if left <= loc < right:
                    add.append(part)
                loc += len(part)
                prev = end
        assert tuple(x for b in add for x in b) == w[left:right]
        assert sum(map(len,set(new+add))) <= sum(map(len,set(blocks)))
        blocks = new+add
        pos += length

    def exact(end,d):
        if pos >= end:
            return
        assert w[pos:end] == w[pos-d:end-d]
        if d<t:
            d *= (t+d-1)//d
            fresh(min(end,pos+d))
        while pos < end:
            copy(d, min(end-pos,d))

    for j in spans:
        fresh(j)
        d = j-R[j]
        for a in range(pos,j+k):
            if w[a]!=w[a-d]:
                exact(a,d)
                fresh(a+1)
        exact(j+k,d)
    fresh(n)
    assert tuple(x for b in blocks for x in b) == w
    assert sum(map(len,set(blocks))) <= raw
    assert raw <= n-len(u) + len(spans)*(h+2*t*(h+1))
    return len(u)


def audit_log():
    def ln(x):
        z = (x-1)/(x+1)
        low = sum(2*z**j/j for j in range(1,122,2))
        return low, low+2*z**123/(123*(1-z*z))
    l2,u2 = ln(F(2))
    l3,u3 = ln(F(3))
    lo,hi = 4*l2/(3*u3),4*u2/(3*l3)
    assert F('0.84123967142860') < lo < hi < F('0.84123967142862')
    assert F('0.15876032857138') < 1-hi < 1-lo < F('0.15876032857140')
    assert 16**2 < F(27,16)**12
    assert F('0.1359') < 4*l2 - F(12,5)*u3 < 4*u2-F(12,5)*l3 < F('0.1360')
    for J in [6,7,10,20,50,100]:
        r = ceil(J*lo)
        assert r == ceil(J*hi) and 27**(r-1) < 16**J < 27**r
    print("PASS rational log bounds and rounded ranks")


def old_pair_test(w):
    """Longest matches by lag, worst L15 logarithmic lower bound."""
    n = len(w)
    prev = [0]*(n+1)
    best = (float('-inf'),)
    longest = 0
    for j in range(n-1,0,-1):
        now = [0]*(j+1)
        for i in range(j):
            if w[i]==w[j]:
                now[i] = 1+prev[i+1]
        longest = max(longest,max(now))
        best = max(best,(max(now)*log(16)-j*log(27/16),j,max(now)))
        prev = now
    return longest,best


def example():
    rng = Random(2601227)
    w = [rng.choice((4,6,9)) for _ in range(1000)]
    w[600:700] = w[:100]
    w[850:950] = w[200:300]
    w = tuple(w)
    y = check_word(w)
    u = audit_cover(w,100,0,12)
    assert u >= 200
    longest,best = old_pair_test(w)
    print("Example: N=1000 k=100 coverage=%d, longest=%d, y bits=%d" %
          (u,longest,y.bit_length()))
    print("Diagnostic only: max(L log16 - j log(27/16))=%.6f at j=%d, L=%d" % best)


def main():
    if not __debug__:
        raise RuntimeError("Enable asserts.")
    audit_log()
    count = 0
    for p,q,D,m in [(27,16,(4,6,9),8),(3,2,(0,1),9),(15,14,(0,1,3,13),5)]:
        for n in range(1,m+1):
            seen = set()
            for w in product(D,repeat=n):
                y = check_word(w,p,q)
                assert 1<=y<=q**n and y not in seen
                seen.add(y)
                count += 1
    print("PASS words and residues:",count)
    tests = 0
    for n in range(1,9):
        for w in product((0,1),repeat=n):
            for k in range(1,n+1):
                for h in range(2):
                    for t in (1,3):
                        audit_cover(w,k,h,t)
                        tests += 1
    rng = Random(1221)
    for w in [(4,)*101,(6,9)*65,(4,6,9,4,9)*23] + [
        tuple(rng.choices((4,6,9),k=60)) for _ in range(20)]:
        for k in [3,6,13,30]:
            for h in [0,1,2]:
                audit_cover(w,k,h,7)
                tests += 1
    print("PASS interval/partition cases:", tests)
    for m in range(1,251):
        y = check_word((4,)*m)
        assert y == ((4*pow(16,-m,11))%11 * 16**m-4)//11
        assert 1<=y<16**m
    print("PASS 250 constant-digit witnesses")
    example()
    print("PASS finite checks only")


if __name__ == '__main__':
    main()
