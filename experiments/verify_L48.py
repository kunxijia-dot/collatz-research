"""L48. Python 3.10+, standard library. Run with python -B verify_L48.py."""
from bisect import bisect_left, bisect_right
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import product
from math import gcd
from sys import argv

if not __debug__:
    raise RuntimeError("Assertions are required")

D = (4, 6, 9)
W = tuple(map(int, '494996646466469994644'))
S = (6,)
X = F(16, 27)
T = X**21
KEY = '499466644'
PAIRS = tuple(product(D, repeat=2))
DELTA = F(1, 10**13)


def C(w, c=0):
    v, power = 0, 1
    for d in w:
        v = v * 27 + (d-c)*power
        power *= 16
    return v


def out(d, f):
    return tuple(f[p] for p in zip(d, d[1:]))


def params(f):
    c = f[6, 6]
    return (C(out(S+W+S, f), c), f[4, 4]-f[4, 6]-f[6, 4]+c)


A = C(W, 6)
exc = dict(zip(PAIRS, map(int, KEY)))
B, h = params(exc)
assert A == 337931722804036685601070
assert B == 68237498287665497031503322 and h == -3
assert (A % 27, B % 3, A % 4, B % 4) == (1, 0, 2, 2)


def real_check():
    # Directly enclose theta*, splitting BOTH second-marker positions.
    groups = defaultdict(list)
    for vals in product(D, repeat=9):
        f = dict(zip(PAIRS, vals))
        b, u = params(f)
        if not u:
            assert not 0 < b < 16*A
        else:
            groups[u].append((b, ''.join(map(str, vals))))
    assert sum(map(len, groups.values())) == 16038
    for group in groups.values():
        group.sort()
    gap = [(1, T, T/(1-T)), (0, T*X, T*X/(1-T)), (0, 0, T*X*X/(1-T))]
    scale = F(16*A, 27**22) * F(2, 5)
    assert 1-X/(1-T) > F(2, 5)
    margin = DELTA/scale
    hits = []
    for j, k, (p, l, r), (q, u, v) in product((0, 1), range(1, 51), gap, gap):
        a, b = (X**k if k < 50 else 0), X**k
        den = (1+l-b*(1+v), 1+r-a*(1+u))
        assert den[0] > F(2, 5)
        num = (j/T+p-b*(q+v), j/T+p+r-a*q)
        ratios = [i/d for i in num for d in den]
        lo, hi = min(ratios), max(ratios)
        for coeff, group in groups.items():
            ll, rr = sorted((coeff*16**21*lo, coeff*16**21*hi))
            start = bisect_left(group, (-16*A*margin-rr, ''))
            end = bisect_right(group, (16*A*(1+margin)-ll, 'z'))
            for base, name in group[start:end]:
                L, R = (base+ll)/(16*A), (base+rr)/(16*A)
                assert F(3785, 10000)+margin < L <= R < F(3788, 10000)-margin
                hits.append((name, j, k, p, q))
    assert set(hits) == {(KEY, 0, 4, 1, 0)}
    print('real boxes: 900, survivors:', len(hits), set(hits))
    # Original L47, single-sided enclosure. The lower-end tau margin
    # is below 1e-6, but the separation in g remains above 1e-13.
    tmax = (1+T/(1-T))/(1+T-X**4/(1-T))
    oldlow = (B+h*16**21*tmax)/(16*A)
    tau_gap = (oldlow-F(3785, 10000))*16*A/(3*16**21)
    assert F(6, 10**7) < tau_gap < F(7, 10**7)
    assert scale*(oldlow-F(3785, 10000)) > DELTA
    print('old lower end, tau margin, g margin:',
          float(oldlow), float(tau_gap), float(scale*(oldlow-F(3785, 10000))))


M3 = 27**21
M2 = 2**363
MOD = M2*M3
LIMIT = 2**232
assert 2*LIMIT**2 < 16*MOD


def backward():
    # t=16*theta. One previous block ends in W, the other ends in S.
    # Earlier marker on the S side at lag r, or no marker (r=0).
    codes = {}
    for I, r in product((0, 1), range(21)):
        U = pow(27*pow(16, -1, M3), r, M3) if r else 0
        z = (B+h*16**21*I*pow(1-U, -1, M3))*pow(A, -1, M3) % M3
        assert (A*z-B)*(1-U) % M3 == h*16**21*I % M3
        th = z * pow(16, -1, M3) % M3
        assert (th % 81 == 27 if I else th % 9 == 3)
        codes.setdefault(z, []).append((I, r))
    assert len(codes) == 22
    print('3-adic classes:', len(codes))
    return codes


def future(left, n=70):
    # Generate blocks forward, include the type of the next block if
    # the last seen marker can still be followed immediately by W.
    mod = 16**n
    xp = [pow(16*pow(27, -1, mod), i, mod) for i in range(n)]

    def grow(pos, starts):
        if pos >= n:
            return
        yield from grow(pos+1, starts)
        yield from grow(pos+21, starts+(pos,))
        yield starts+(pos,)

    forced = (0, 21) if left else (4,)
    first = 42 if left else 26
    for L in (forced, *grow(first, forced)):
        U = sum(xp[i] for i in L) % mod
        V = sum(xp[i] for i in L if i+21 in L)
        # Compute H from actual digits, entirely separately from U, V.
        d = [6]*(n+1)
        for i in L:
            d[i+1:i+22] = W
        d = d[:n+1]
        di, ei = C(d[:n]), C(out(d, exc))
        for last in ([0, 1] if L[-1]+21 >= n else [0]):
            yield U, (V+last*xp[L[-1]]) % mod, di, ei


def recover(u, m, H):
    # u = 16*theta mod m. Required a<=0.38H and 0<v=b/16<=H/16.
    r0, r, t0, t = m, u, 0, 1
    while r > H:
        q, rem = divmod(r0, r)
        r0, r, t0, t = r, rem, t, t0-q*t
    assert r0*abs(t)+r*abs(t0) == m and (r-t*u) % m == 0
    if t <= 0 or not 3785*16*t < 10000*r < 3788*16*t:
        return None
    d = gcd(r, 16*t)
    a, b = r//d, 16*t//d
    if b > H or b % 32 != 16 or (a-u*(b//16)) % m:
        return None
    return a, b


def sieve(codes):
    n = 70
    mod = 16**n
    inv27 = pow(27, -n, mod)
    L, R = list(future(True)), list(future(False))
    hist = defaultdict(list)
    for ul, vl, dl, el in L:
        for ur, vr, dr, er in R:
            tau = (vl-vr)*pow(ul-ur, -1, mod) % mod
            t = (B//2+h*2**83*tau)*pow(A//2, -1, M2) % M2
            hist[t].append((dl, el, dr, er))
    print('2-adic prefixes:', len(L), len(R), len(hist), flush=True)
    assert (len(L), len(R), len(hist)) == (106, 623, 17794)
    # Repeat the old height test separately, then impose 3-adic filters.
    old, new = set(), set()
    counts = Counter()
    passing = set()
    inv = pow(M2, -1, M3)

    def test(pair, data, group):
        if pair is None:
            return
        a, b = pair
        (new if group == 'new' else old).add(pair)
        for dl, el, dr, er in data:
            counts[group] += 1
            H1 = (a*dl-b*el)*inv27 % mod
            H2 = (a*dr-b*er)*inv27 % mod
            assert H1 == H2
            if min(H1, mod-H1) < b:
                counts[group+'-pass'] += 1
                passing.add((a, b, H1 if H1 < mod//2 else H1-mod))
    for t, data in hist.items():
        test(recover(t, M2, 2**182), data, 'old')
        for z in codes:
            u = t+M2*((z-t)*inv % M3)
            assert u % M2 == t and u % M3 == z
            pair = recover(u, MOD, LIMIT)
            if '--cross-check' in argv:
                assert pair == alternative(u, MOD, LIMIT)
            test(pair, data, 'new')
    print('distinct slopes:', len(old), len(new), 'counts:', counts)
    assert (len(old), counts['old'], counts['old-pass']) == (13, 329, 0)
    assert (len(new), counts['new'], counts['new-pass']) == (32, 994, 13)
    assert passing == {(a0, b0, root_h)}
    print('unique surviving (a,b,H) confirmed')


# These constants are derived from the two symbolic loops, independently
# of the sieve. All displayed big integers are recomputed here.
U43, V26 = S+W+W, S*5+W
C1, C2 = C(U43), C(V26)
E1, E2 = C(out(U43+S, exc)), C(out(V26+S, exc))
D1, D2 = 27**43-16**43, 27**26-16**26
theta = F(E1*D2-E2*D1, C1*D2-C2*D1)
a0, b0 = theta.numerator, theta.denominator
root_h, remainder = divmod(a0*C1-b0*E1, D1)
assert remainder == 0 and root_h*D2 == a0*C2-b0*E2
assert 2**201 < b0 < 2**202 and b0 % 32 == 16
assert 0 < a0 < b0 and -a0 < root_h < 0
assert 3785*b0 < 10000*a0 < 3788*b0
assert 16*A*a0-b0*B != 0


def alternative(u, m, H):
    # Optional independent 2D reduction. The two generators are (u,16), (m,0).
    a, b, c, d = u, 16, m, 0
    while True:
        norm = a*a+b*b
        if c*c+d*d < norm:
            a, b, c, d = c, d, a, b
            continue
        dot = a*c+b*d
        if 2*abs(dot) <= norm:
            break
        q = (2*dot+norm)//(2*norm)
        c -= q*a
        d -= q*b
    if b < 0:
        a, b = -a, -b
    if (b <= H and b % 32 == 16 and 3785*b < 10000*a < 3788*b
            and gcd(a, b) == 1 and (a-u*(b//16)) % m == 0):
        return a, b
    return None


def test_change_of_state():
    # Exact block checks of the centered state Z for every possible neighbor.
    c = exc[6, 6]
    u = exc[6, 4]-c
    for a, b in [(a0, b0), (1, 0), (0, 1)]:
        P = 16*A*a-b*B
        Q = b*h*16**21

        def Z(H, i):
            return 16**20*(16*(11*H+b*c-6*a)-11*b*u*i)

        for i, j in product(range(2), repeat=2):
            block = W if i else S
            end = W if j else S
            n = len(block)
            old = 17
            new = F(27**n*old+b*C(out(block+end[:1], exc))-a*C(block), 16**n)
            lhs = 16**n*Z(new, j)-27**n*Z(old, i)
            assert lhs == (11*16**20*(Q*j-P) if i else 0)


def unpack(last):
    return S if last == 6 else W


def predecessors(node):
    H, last = node
    block = unpack(last)
    n = len(block)
    for d in (4, 6):
        w = (d,)+block
        prev, rem = divmod(16**n*H-b0*C(out(w, exc))+a0*C(w[:-1]), 27**n)
        if not rem and 4*a0-9*b0 <= 11*prev <= 9*a0-4*b0:
            yield (prev, d)


def at_start(node):
    H, last = node
    w = unpack(last)
    g = len(w)-1
    first, rem = divmod(16**g*H-b0*C(out(w, exc))+a0*C(w[:-1]), 27**g)
    return None if rem else first


def check_graph():
    root = (root_h, 6)
    todo = [root]
    graph = {}
    while todo:
        v = todo.pop()
        if v in graph:
            continue
        graph[v] = set(predecessors(v))
        todo.extend(graph[v])
        assert len(graph) <= 8
    assert len(graph) == 8
    impossible = [v for v in graph if at_start(v) is None]
    assert len(impossible) == 1 and not graph[impossible[0]]
    live = set(graph) - set(impossible)
    nxt = {p: {v for v in live if p in graph[v]} for p in live}
    assert len(nxt[root]) == 2
    assert all(len(nxt[p]) == 1 for p in live if p != root)
    cycles = set()
    labels = {root: 'SWW... or SSSSSW...'}
    for q in nxt[root]:
        path = [root]
        while q != root:
            assert q not in path
            path.append(q)
            q, = nxt[q]
        word = ''.join('S' if p[1] == 6 else 'W' for p in path)
        cycles.add(word)
        for k in range(1, len(path)):
            v = path[k]
            assert labels.get(v, word[k:]) == word[k:]
            labels[v] = word[k:]
    assert cycles == {'SWW', 'SSSSSW'} and set(labels) == live
    assert all(-2*a0 < at_start(v) < 0 for v in live)
    print('a, b, H:', a0, b0, root_h)
    print('backward graph:', len(graph), 'nodes,', len(live), 'legal phases')
    print('phase | H at first digit | residue modulo b')
    residues = set()
    for v in sorted(live, key=lambda x: labels[x]):
        H0 = at_start(v)
        r = -H0*pow(a0, -1, b0) % b0
        assert 2 <= r < b0 and (11*r+6) % A == 0 and b0 % A == 0
        print(labels[v], H0, r, sep=' | ')
        residues.add(r)
    assert len(residues) == 7
    # A separate direct L44 descent on these same initial classes.
    oldword = tuple(map(int, '469969699449649494964'))
    small = C(oldword, 6)
    assert 0 < small < A and (small-A) % 11 == 0
    print('L44 ratio:', small, '/', A)
    return live, nxt, labels


def replay(live, nxt, labels):
    # CRT at the entry phase gives positive finite examples. No search
    # for an infinite positive orbit is being done.
    trials = 0
    for v in live:
        H0 = at_start(v)
        residue = -H0*pow(a0, -1, b0) % b0
        for choices in product((0, 1), repeat=3):
            p = v
            data = ()
            for choice in choices:
                while True:
                    data += unpack(p[1])
                    if len(nxt[p]) == 2:
                        p = sorted(nxt[p])[choice]
                    else:
                        p, = nxt[p]
                    if p[0] == root_h:
                        break
            target = out(data+S, exc)
            # Need one extra digit to evaluate the last adjacent pair.
            n = len(data)+1
            m = 16**n
            y = -C(data+S)*pow(27, -n, m) % m
            assert (residue-y) % 16 == 0
            y += m*((residue-y)//16*pow(m//16, -1, b0//16) % (b0//16))
            z, rem = divmod(a0*y+H0, b0)
            assert rem == 0 and 0 < z < y
            begin_y = y
            for d, e in zip(data, target):
                yy, zz = (27*y+15)//16, (27*z+15)//16
                assert (16*yy-27*y, 16*zz-27*z) == (d, e)
                y, z = yy, zz
            assert b0*z-a0*y == root_h
            assert 16*((27*y+15)//16)-27*y == 6 and y > begin_y
            trials += 1
    print('finite CRT replays:', trials)
    assert trials == 56


def factor_keys(n):
    # Small trial division, used for order certificates only.
    d = 2
    while d*d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        yield n


def missing_factors():
    from math import lcm
    primes = (12043, 351359, 9775098383)
    orders = (12042, 175679, 4887549191)
    for p, period in zip(primes, orders):
        assert list(factor_keys(p)) == [p] and A % p == 0
        step = 27*pow(16, -1, p) % p
        assert pow(step, period, p) == 1
        assert all(pow(step, period//q, p) != 1 for q in factor_keys(period))
    Fcount = list(range(1, 22))
    for _ in range(21, 400):
        Fcount.append(Fcount[-1]+Fcount[-21])
    periods = orders+(lcm(*orders),)
    assert periods[-1] == 1477105703084278134
    exponents = []
    for R in periods:
        s = next(i for i in range(1, 390) if 21*Fcount[i+1] >= R)
        assert 21*Fcount[s] < R
        bound = (27**(s-1)+1)//2
        k = bound.bit_length()-1
        assert bound > 2**k
        exponents.append((s, k))
    assert exponents == [(49, 227), (73, 341), (168, 793), (348, 1648)]
    print('missing prime factors (s, power of two):', exponents)


if __name__ == '__main__':
    real_check()
    test_change_of_state()
    missing_factors()
    classes = backward()
    assert classes[16*a0*pow(b0, -1, M3) % M3] == [(1, 5)]
    replay(*check_graph())
    sieve(classes)
    print('All finite checks passed.')
