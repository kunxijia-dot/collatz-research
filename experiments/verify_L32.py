"""Finite tests for L32. Python >=3.10, standard library only.
python -B verify_L32.py
The FFT checks are numerical. The mask, congruence, support, and constant
checks are integer or rational. None proves the infinite orbit assertion.
"""
from math import pi, sin, cos, sqrt, factorial
from fractions import Fraction as F
from itertools import product
from collections import Counter
from cmath import exp
from random import Random

D = (4, 6, 9)
DC = (-11, -9, -6)


def fft(v, sign=-1):
    """Unnormalized radix-two FFT x[k]=sum_j v[j] exp(sign 2 pi i jk/n)."""
    v = list(v)
    n = len(v)
    assert n > 0 and n & (n-1) == 0
    j = 0
    for i in range(1, n):
        m = n >> 1
        while j & m:
            j ^= m
            m >>= 1
        j ^= m
        if j > i:
            v[j], v[i] = v[i], v[j]
    m = 1
    while m < n:
        roots = [exp(sign*1j*pi*i/m) for i in range(m)]
        for j in range(0, n, 2*m):
            for i in range(m):
                x = v[j+i]
                t = v[j+i+m]*roots[i]
                v[j+i], v[j+i+m] = x+t, x-t
        m *= 2
    return v


def v2(x):
    assert x
    return (x & -x).bit_length()-1


def centers(n, digits):
    p, q = 27**n, 16**n
    c = F(digits[0]+digits[-1], 22)*(1-F(q, p))
    return p, q, c


def make_points(n, digits):
    p, q, c = centers(n, digits)
    out = {}
    for w in product(digits, repeat=n):
        a = sum(d*27**(n-1-i)*16**i for i, d in enumerate(w))
        r = (-a*pow(p,-1,q)) % q
        s = (p*r+a)//q
        assert 1 <= r < q and 1 <= s < p
        assert q*s == p*r+a
        assert abs(F(a,p)-c) <= F(5,22)*(1-F(q,p))
        assert r not in out
        out[r] = s
    assert len(set(out.values())) == 3**n
    return out


def direct(y, n, digits):
    for j in range(n):
        ok = [d for d in digits if (27*y+d)%16 == 0]
        if not ok:
            return j
        y = (27*y+ok[0])//16
    return n


def grid(n, t):
    # h=sum_j a_j*16^(n-1-j). j=0 acts on the lowest input digit.
    grid = [0]
    for j in range(n):
        grid = [16*x+v for x in grid for v in
                (range(16) if j == t else (0,4,8,12))]
    return grid


def diff_counts(n, t):
    # Exact integer differences, including all carries.
    a = {0: 1}
    for j in range(n):
        nxt = Counter()
        b = range(16) if t == j else (0,4,8,12)
        ds = Counter(x-y for x in b for y in b)
        for h, u in a.items():
            for d, v in ds.items():
                nxt[16*h+d] += u*v
        a = nxt
    return a


def check_mask(n, t, pts):
    q = 16**n
    hz = grid(n, t)
    size = len(hz)
    assert size == (4**n if t < 0 else 4**(n+1))
    assert len(set(hz)) == size
    assert max(hz)-min(hz) < q
    assert 12*(sum(h*h for h in hz)*size - sum(hz)**2) < (q*size)**2
    # A dyadic character of order 2^a has zero sum iff the weights
    # at each pair a half-period apart are equal.
    killed = set()
    for k in range(4*n):
        step = 1 << (4*n-k-1)
        counts = Counter(h % (2*step) for h in hz)
        if all(counts[x ^ step] == c for x, c in counts.items()):
            killed.add(k)
    want = {4*j+b for j in range(n) for b in (0,1)}
    diffs = {v2(r-s) for r in pts for s in pts if r != s}
    assert diffs == want
    if t >= 0:
        want |= {4*t+2, 4*t+3}
    assert killed == want
    if n <= 3:
        assert Counter(h-g for h in hz for g in hz) == diff_counts(n,t)
    return killed


def endpoint_transform(n, digits, h):
    # No use of the start representative. Products computed on Z/(27^n).
    p = 27**n
    f = 1+0j
    for i in range(n):
        a = (h*27**i*pow(16,-1-i,p))%p
        f *= sum(exp(2j*pi*((a*d)%p)/p) for d in digits)
    return f


def packet(n, t, digits, pts, cache):
    p, q, c = centers(n,digits)
    size = len(grid(n,t))
    counts = diff_counts(n,t)
    assert sum(counts.values()) == size**2
    assert len(counts) <= (7**n if t < 0 else 31*7**(n-1))
    coeff = [0j]*q
    second = 0.
    for d, count in counts.items():
        if d not in cache:
            cache[d] = endpoint_transform(n, digits, d)
        val = cache[d]
        second += count*abs(val)**2/size**2
        coeff[d%q] += count*val*exp(-2j*pi*d*float(c)/q)/size**2
    assert 3**n-1e-6 <= second <= 5*3**n+1e-6
    out = fft(coeff)
    assert max(abs(x.imag) for x in out) < 2e-8
    # Independently evaluate the positive kernel at selected y.
    rng = Random(n*200+t)
    for y in [0,1,min(pts),max(pts),q-1]+[rng.randrange(q) for _ in range(4)]:
        check = 0.
        for s in pts.values():
            z = float(F(s,p)-(F(y)+c)/q)
            u = 1.
            for j in range(n):
                v = z*16**(n-1-j)
                choices = range(16) if j==t else (0,4,8,12)
                u *= abs(sum(exp(2j*pi*v*a) for a in choices)/len(choices))**2
            check += u
        assert abs(out[y]-check)<1e-7
    return [x.real for x in out]


# Exact finite-window certificates. No trig library in these checks.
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


def semicircles():
    acc = {0:0}
    for t, expected in enumerate([8,6,4,0],1):
        q = 16**t
        nxt = {}
        for a0,w in acc.items():
            for b in range(16):
                a = a0+b*(q//16)
                if not a%2:
                    continue
                c = a*27**(t-1)
                x,y = sorted([2*c%q,5*c%q])
                cost = 16*w+q-max(x,y-x,q-y)
                if 2*cost < q:
                    nxt[a] = cost
        acc = nxt
        assert len(acc) == expected
        if t == 3:
            assert acc == {2579:2007,455:1925,3641:1925,1517:2007}
            assert (pow(27,342,q)*3641)%q == pow(27,1024,q) == 1
    print("PASS open semicircle counts 8,6,4,0")


def window_certificates():
    pi_bounds()
    semicircles()
    # (t, odd a, number of overlapping words, lower bound in thousandths)
    cases = [(1,1,1,333),(2,57,1,220),(3,3641,1,23),
             (4,29127,8,38),(5,167481,8,45),(6,6281121,16,29),
             (7,44050527,16,30),(8,1654663263,16,16),
             (9,19820173217,32,5)]
    for t,a,length,bound in cases:
        q = 16**t
        words = [0]
        for j in range(t):
            words = [27*z+16**j*d for z in words for d in D]
        z = [scaled_phase(a*w,q) for w in words]
        sx, sy = map(sum,zip(*z))
        # Each coordinate error < 3/S. Product error per dot product
        # <= 12/S+18/S^2 < 13/S.
        den = len(z)*SCALE**2
        err = 13*len(z)*SCALE
        g = [x*sx+y*sy for x,y in z]
        states = 3**(t-1)
        cost = [0]*states
        for j in range(length):
            edge = [x+cost[i%states] for i,x in enumerate(g)]
            cost = [min(edge[i:i+3]) for i in range(0,len(g),3)]
        lo = F(min(cost)-length*err,den*length)
        hi = F(min(cost)+length*err,den*length)
        if t>=4:
            assert min(g)+err < 0
        assert lo > F(bound,1000)
        assert hi-lo < F(1,10**10)
        print("PASS t=%d a=%d L=%d single_min~%.9f average_min~%.9f > %d/1000" %
              (t,a,length,min(g)/den,float(lo),bound))


def suffix_projection(n,digits,starts,ff,ss):
    # Check the projection with exits INCLUDED, independently from the FFT.
    q = 16**n
    for t in range(1,n//2+1):
        mod, pre = 16**t,16**(n-t)
        for a in (1,57,3641):
            b = (a*27**n)%mod
            via_fft = sum(ff[h]*ss[h] for h in range(b,q,mod))/pre
            rhs = 0j
            for y in range(1,16**(n//2)+1):
                if direct(y,n-t,digits) < n-t:
                    continue
                u = y
                for j in range(n-t):
                    d = next(d for d in digits if (27*u+d)%16==0)
                    u = (27*u+d)//16
                phase = a*27**t*u
                z = sum(exp(-2j*pi*((phase+a*sum(
                          d*16**i*27**(t-1-i) for i,d in enumerate(w)))%mod)/mod)
                        for w in product(digits,repeat=t))
                if y in starts:
                    v = u
                    for j in range(t):
                        d = next(d for d in digits if (27*v+d)%16==0)
                        v = (27*v+d)//16
                    assert (mod*v-27**t*u)*a % mod == (-phase)%mod
                rhs += z/3**(((y-1).bit_length()+3)//4)
            assert abs(via_fft-rhs) < 5e-8


def sparse_start_test(n, digits, starts, ss):
    # Tests the linearly reweighted odd frequencies and the two-sided
    # estimate against direct prefix and full tests at EVERY residue.
    q = 16**n
    for m in range(n):
        tail = n-m
        C = diff_counts(tail,-1)
        assert len(C) == 7**tail
        wt = Counter()
        for j in range(16**m):
            for d,z in C.items():
                h = (1+d+j*16**tail)%q
                wt[h] += z
        assert all(h%4==1 for h in wt)
        norm = sum(wt.values())
        assert norm == 16**m * 16**tail
        assert len(wt) <= 16**m*7**tail
        assert abs(sum(w*abs(ss[h])**2 for h,w in wt.items())/norm-len(starts)) < 1e-7
        vals = fft([ss[h]*wt[h]/norm for h in range(q)])
        for y,x in enumerate(vals):
            if y in starts:
                assert abs(x-1) < 1e-8
            elif direct(y,m,digits) < m:
                assert abs(x) < 1e-8
            else:
                assert abs(x) <= 1+1e-8


def shifted_grids(n, digits, starts, ss, ff):
    # All b=1 mod 4 for the LINEAR, equally weighted estimator.
    # Circular cross-correlation via the Fourier convolution identity.
    q = 16**n
    k = n//2
    raw = [s*f for s,f in zip(ss,ff)]
    raw_hat = fft(raw)
    ys = [(y,3**(-(((y-1).bit_length()+3)//4))) for y in range(1,16**k+1)]
    tn = sum(w for y,w in ys if y in starts)
    for m in range(k,n):
        hz = [u*16**(n-m)+v for u in range(16**m) for v in grid(n-m,-1)]
        assert len(set(hz)) == 16**m * 4**(n-m)
        assert all(h%4==0 for h in hz)
        tm = sum(w for y,w in ys if direct(y,m,digits)==m)
        mu = [0j]*q
        for h in hz:
            mu[(-h)%q] = 1/len(hz)
        hat = fft(mu)
        vals = fft([a*b/q for a,b in zip(raw_hat,hat)],1)
        for b in [1,5,9,q-3]:
            assert abs(vals[b]-sum(raw[(b+h)%q] for h in hz)/len(hz)) < 1e-8
        ms = sum(abs(v-tn)**2 for v in vals[1::4])*4/q
        assert ms <= (tm-tn)**2 + 1e-8
        for y in [0,1,min(starts),q-1]:
            diag = sum(abs(hat[(r-y)%q])**2 for r in starts)
            assert (diag < 1+1e-8 and diag >= 0)
            if y in starts:
                assert abs(diag-1) < 1e-8
            if direct(y,m,digits)<m:
                assert diag < 1e-8


def group_by_conductor(n, pts, digits):
    q = 16**n
    f = [0j]*q
    for y in range(1, 16**(n//2)+1):
        f[y] = 3**(-(((y-1).bit_length()+3)//4))
    p = [0j]*q
    for y in pts:
        p[y] = 1.
    a, b = fft(f), fft(p,1)
    suffix_projection(n,digits,pts,a,b)
    sparse_start_test(n,digits,pts,b)
    shifted_grids(n,digits,pts,b,a)
    for m in range(n+1):
        mod = 16**m
        ys = {y%mod for y in pts}
        exact = F(3,16)**(n-m)*sum(
            F(1,3**(((y-1).bit_length()+3)//4))
            for y in range(1,16**(n//2)+1) if y%mod in ys)
        calc = sum(a[h]*b[h] for h in range(0,q,q//mod))/q
        assert abs(calc-float(exact)) < 5e-8


def constants():
    # pi < 22/7. Rational Taylor upper bounds for exp.
    def upper(x):
        return (sum(x**j/factorial(j) for j in range(16))+
                x**16/factorial(16)/(1-x/17))
    t = F(5,7)
    assert upper(t) < F(41,20)
    assert (1-t*t/6)**2 > F(5,6)
    assert (upper(t)-1)**2/3 < F(3,8)
    assert upper(2*t) < 5
    assert F(5,6)-F(1,5) > F(3,5) > F(3,8)+F(1,5)
    print("PASS rational margins")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    constants()
    window_certificates()
    total = 0
    for n in range(1,5):
        p, q, _ = centers(n,D)
        pts, ctrl = make_points(n,D), make_points(n,DC)
        assert set(ctrl) == {(y + 15*pow(11,-1,q))%q for y in pts}
        assert set(ctrl.values()) == {(y+15*pow(11,-1,p))%p for y in pts.values()}
        assert 1 in ctrl and 1 not in pts
        for digits, valid, name in ((D, pts,"H1"),(DC,ctrl,"control")):
            group_by_conductor(n,valid,digits)
            cache = {}
            bad = [direct(y,n,digits) for y in range(q)]
            assert {y for y,x in enumerate(bad) if x==n} == set(valid)
            low = [float("inf")]*q
            for t in range(-1,n):
                killed = check_mask(n,t,valid)
                out = packet(n,t,digits,valid,cache)
                if t < 0:
                    assert abs(out[1]-out[1+q//4])<1e-8
                    if n == 1 and digits == D:
                        print("N=1 H1 basic grid score at y=1 and 5:", out[1], out[5])
                        assert out[1] > 5/6 and 1 not in valid and 5 in valid
                    continue
                for y,x in enumerate(out):
                    if bad[y]==n:
                        assert x>5/6
                    if bad[y]==t:
                        assert all(v2(r-y) in killed for r in valid)
                        assert x<3/8
                    low[y]=min(low[y],x)
            assert {y for y,x in enumerate(low) if x>=.6} == set(valid)
            worst_false = max(x for y,x in enumerate(low) if y not in valid)
            worst_true = min(low[y] for y in valid)
            print("N=%d %-7s tested=%d valid=%d max_invalid=%.9f min_valid=%.9f y1=%.9f" %
                  (n,name,q,len(valid),worst_false,worst_true,low[1]))
            total+=q
    print("PASS masks, endpoint FFT, conductor, suffix, sparse and shifted-grid L2 tests.",total,"residue tests")
    print("Finite tests only")


if __name__=="__main__":
    main()

