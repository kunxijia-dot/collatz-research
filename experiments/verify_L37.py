"""L37. Exact finite parts of the proof and separate sample tests.
Python 3.10+, standard library only. Run without -O.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, gcd, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

a = Q(16, 27)
M = 1 / (1 - a*a)
B = 11*M/27
T = 1 - 2*(a**2 + a**4)
E0, E1, E2 = (Q(1, 10**k) for k in (2, 8, 20))

STARTS = (
    1284557936532994956953466670966361158878487293817699701635,
    2110831866612831772262756314698988420700154193602552201216,
    3485917616613875411635631022549693750845880246736466787971,
    5266683654110399826254944235281179766427925330534139431824,
)


def prefix_minimum(n, required):
    """Independent CRT calculation for every word with specified ones.
    Keep (placed ones, A) where 16^i*S_i = 27^i*S_0 - 11*A.
    """
    rows = [((), 0)]
    for i in range(n):
        nxt = []
        for ones, A in rows:
            if i not in required:
                nxt.append((ones, 27*A))
            if not ones or ones[-1] < i-1:
                nxt.append((ones + (i,), 27*A + 16**i))
        rows = nxt
    D = 16**n
    inv = pow(27**n, -1, D)
    points = []
    for ones, A in rows:
        r = 11*A*inv % D
        s = r + D*((162-r)*pow(D, -1, 297) % 297)
        assert 0 < s < 297*D and s % 297 == 162
        x = s
        for i in range(n):
            e = int(i in ones)
            assert x % 16 == e and x % 11 == 8
            x = (27*x-11*e)//16
        assert D*x == 27**n*s-11*A
        points.append((s, ones))
    assert len(set(s for s,_ in points)) == len(points)
    return len(rows), *min(points)


def bounds():
    assert B == Q(27, 43) and a*M == Q(432, 473)
    assert 1-B/162 > a*M and (1-B/162)**2 > a
    checks = [
        (1, (0,), (1, 2241, (0,)), E0),
        (7, (0,), (13, 18979380945, (0,)), E1),
        (19, (0,2,4,6), (233, 176575550163659659679697, (0,2,4,6,8,12,17)), E2)
    ]
    for n, forced, expected, tol in checks:
        triple = prefix_minimum(n, forced)
        assert triple == expected
        error = 22*M*M*11/(27*triple[1])
        assert error < tol-Q(1,10**21)
        print("CRT", n, triple, "error <", float(tol))
    assert (1-B/2241)**4 > a
    assert 1-4*a**3*M/(1+a**3*M) > E0
    assert 2-4*a*a > E0 and T > E0
    assert 1-2*a**2-2*M*a**5 > E1
    assert 1-2*a**2-M*a**4 > E1
    assert T-2*M*a**8 > E1 and T-M*a**7 > E1
    assert 2*a**6-T-M*a**8 > E1
    assert 2*a**7-T-M*a**17 > E1
    assert 1-M*a*a > 0 and T-a**6 > E1


def separate(target, start, tol):
    """Exclude ALL nonadjacent tails beginning at start by interval gaps.
    Digit 0 gives at most M*a^(k+1), digit 1 gives at least a^k.
    Return the two-sided gap position and a lower bound on distance.
    """
    r, margin = target, Q(1)
    for k in range(start, 79):
        lo, hi = M*a**(k+1), a**k
        if r > lo+tol and r < hi-tol:
            return k, min(margin, r-lo, hi-r)
        if r > lo+tol:
            margin = min(margin, r-lo)
            r -= hi
        elif r < hi-tol:
            margin = min(margin, hi-r)
        else:
            raise AssertionError(("unresolved", k))
    raise AssertionError(("increase depth", start))


def first_order():
    k, gap = separate(2*a**7-T, 9, E1)
    assert k == 25 and gap > E1
    print("jump 7 before X, excluded at", k, "gap", float(gap))
    # P is a finite nonadjacent sum from i=6. Follow the digits of T
    # while P can still be smaller than T before adding the next term.
    r, ones, candidates = T, [], {}
    for j in range(6, 40):
        lo, hi = M*a**(j+1), a**j
        if r >= hi:
            assert r-lo > E2  # taking zero here forces P < T - E2
            assert j-1 not in ones
            r -= hi
            ones.append(j)
        else:
            v = hi-r
            assert v > E2
            if j-1 not in ones:
                # If a later positive term is used, the entire negative
                # part is smaller than that term. Otherwise test v.
                if v > M*a**(j+2)+E2:
                    candidates[j] = 0
                    print("j", j, "tail too small", float(v-M*a**(j+2)))
                else:
                    k, margin = separate(v, j+2, E2)
                    assert margin > E2
                    candidates[j] = k
                    print("j", j, "excluded at", k, "gap", float(margin))
            if j == 39:
                assert r > lo+E2  # zero here also forces P < T - E2
            else:
                assert r <= lo
    assert ones == [6,10,12,15,18,20,22,25,29,31,34]
    assert candidates == {8:34, 9:63, 14:32, 17:78, 24:44, 27:34,
                          28:46, 33:67, 36:0, 37:0, 38:52, 39:47}

def trajectory(t):
    assert t % 11 == 6
    s = [27*t]
    bits = []
    for _ in range(56):
        e = s[-1] % 16
        assert e in (0, 1) and not (e == 1 and bits and bits[-1])
        v = 27*s[-1]-11*e
        assert v % 16 == 0
        s.append(v//16)
        bits.append(e)
    assert bits[-1] == 0 and s[-1] % 16 not in (0, 1)
    return s, bits


def examples(t):
    S, E = trajectory(t)
    J = [i for i,e in enumerate(E) if e]
    assert all(s % 11 == 8 for s in S)
    assert all(S[i] % 297 == 162 and S[i] % 16 == 1 for i in J)
    assert all(S[i+1] % 27 == e for i,e in enumerate(E))
    last = None
    for p,q in zip(J,J[1:]):
        g = q-p
        C = S[q]//27**(g-1)
        assert gcd(C, 66) == 1 and 16**g*C == 27*S[p]-11
        if last is not None:
            assert gcd(last, C) == 1
        last = C
        for i in range(p+1,q+1):
            assert S[i] == 27**(i-p-1)*16**(q-i)*C
    # Exact determinants for all 57 states, including the exit state.
    signs = [0,0,0]
    A = {}
    for i in range(len(S)):
        A[i,0] = 0
        for h in range(1,len(S)-i):
            A[i,h] = 27*A[i,h-1]+16**(h-1)*E[i+h-1]
    for i in range(len(S)):
        for h in range(1,(len(S)-i-1)//2+1):
            for k in range(h,len(S)-i-h):
                d = S[i]*S[i+h+k]-S[i+h]*S[i+k]
                assert 16**h*d == 11*(S[i+k]*A[i,h]-S[i]*A[i+k,h])
                sign = (d > 0)-(d < 0)
                assert sign == (1 if A[i,h] else -int(bool(A[i+k,h])))
                signs[1-sign] += 1
    assert sum(signs) == 15022
    # Exact products up to the last jump. Each tuple in the same
    # (jump multiset, total delay) class has the same product by (1).
    # Equality of actual and predicted counts then checks injectivity.
    n, K = J[-1]+1, len(J)
    for i in range(n):
        q = next(q for q in J if q >= i)
        assert 27**(q-i)*S[i] == 16**(q-i)*S[q]
    for m in range(1,5):
        jp = {prod(row) for row in combinations_with_replacement([S[i] for i in J],m)}
        assert len(jp) == comb(K+m-1,m)
        target = comb(K+m-1,m) + (n-K)*comb(K+m-1,m-1)
        actual = len({prod(row) for row in combinations_with_replacement(S[:n],m)})
        assert actual == target
    return n, K, comb(n+3,4), len(jp), actual, tuple(signs), independence(S, J)


def independence(S, J):
    P = prod(S[i] for i in J)
    g = [gcd(S[i], P//S[i]) for i in J]
    assert all(x < S[i] for x,i in zip(g,J))
    return max(g)


def split3(x):
    k = 0
    while x % 3 == 0:
        k += 1
        x //= 3
    return k, x


def verify_941(path):
    import json
    from collections import Counter
    data = json.loads(path.read_text(encoding="utf-8"))
    rows = data["rows"]
    S, E = trajectory(STARTS[0])
    assert list(map(int, data["metadata"]["state_s"])) == S
    assert list(map(int, data["metadata"]["digits_e"])) == E
    J = [i for i,e in enumerate(E) if e]
    assert len(rows) == 941 and J[0] == 0 and J[-1] == 53
    assert independence(S, J) == 1422225
    weights = [tuple(r["w"]) for r in rows]
    assert len(set(weights)) == len(weights)
    assert all(len(w) == 53 and sum(w) == 689 and 0 <= min(w) <= max(w) <= 26
               for w in weights)
    sums = {sum(c*x for c,x in zip(w,S)) for w in weights}
    assert len(sums) == 1 and sums.pop() == int(data["metadata"]["weighted_sum"])
    f = [i for i,r in enumerate(rows) if r["group72"]]
    assert len(f) == 72
    m = 3**7
    t = STARTS[0]
    assert t % 3 == 2 and t % m == 1193
    base = t*16**2*pow(-11,-1,m) % m
    assert base == 269
    for level, order in ((5,18),(6,54),(7,162)):
        assert next(j for j in range(1,200) if pow(base,j,3**level)==1) == order
    X = [split3(x) for x in S[:53]]
    before = [None] + [max(j for j in J if j < i) for i in range(1,53)]
    after = [min(j for j in J if j >= i) for i in range(53)]
    marks = [0] + [(S[p]//27)%3 for p in before[1:]]
    assert all((S[p]//27)%3 == int(p-r==2) for r,p in zip(J,J[1:]))
    values = []
    jump_weights = set()
    for w in weights:
        v2 = sum(c*((x & -x).bit_length()-1) for x,c in zip(S,w))
        v3 = sum(k*c for (k,u),c in zip(X,w))
        u3 = prod(pow(u,c,m) for (k,u),c in zip(X,w)) % m
        assert v2 == 4*sum(c*(q-i) for i,(q,c) in enumerate(zip(after,w)))
        assert v3 == 3*w[0] + 3*sum(w[i]*(i-before[i]-1) for i in range(1,53))
        mark = sum(d*c for d,c in zip(marks,w)) % 3
        expected = (pow(-11,689,m)*pow(16,-(v3//3+689),m)*pow(base,w[0],m)
                    *(1-729*pow(11,-1,m)*mark)) % m
        assert u3 == expected
        values.append((v2, v3, u3, w[0], mark))
        jump_weights.add(tuple(sum(c for q,c in zip(after,w) if q==p) for p in J))
    assert len(jump_weights) == 941

    def counts(keys):
        hist = Counter(keys)
        return len(hist), sum(v*(v-1)//2 for v in hist.values())

    for group, expected in [(values, [(225,2335), (229,2510), (923,18)]),
                            ([values[i] for i in f], [(58,15), (57,20), (72,0)])]:
        got = [counts(v[b:e] for v in group) for b,e in [(0,1),(1,2),(0,2)]]
        assert got == expected
        print(len(group), "(classes,pairs) for v2,v3,both", got)
    for k, expected in enumerate([(937,4)]*3+[(939,2)]*3+[(941,0)],1):
        got = counts((x,y,u%3**k) for x,y,u,_,_ in values)
        assert got == expected
        print("level", k, got)
    assert counts((x,y,w0) for x,y,u,w0,j in values) == (939,2)
    assert counts((x,y,w0,j) for x,y,u,w0,j in values) == (941,0)
    seen, ties = {}, []
    for i,(x,y,u,w0,j) in enumerate(values):
        key = (x,y,u%729)
        if key in seen:
            h = seen[key]
            ties.append((h+1,i+1,key,w0,values[h][4],j))
        seen[key] = i
    assert ties == [(366,367,(2928,2253,463),6,1,0),
                    (575,576,(2896,2037,598),20,2,1)]
    print("level 6 ties, one-based file order", ties)


def switching_check():
    """Finite arithmetic behind section 8, no assumption of a long orbit."""
    assert 14**4 > 27**3 and 14**2 > 27 and 16**6 > 27**5
    n, s = 5800, 2**200
    assert 16**(6*n) > 27**(5*n+1)*(26*n+1)**6*s**6
    for t in STARTS:
        S, E = trajectory(t)
        n = len(E)
        cap = [0 if e else 26 if (i==0 or E[i-1]) and
               (i==n-1 or E[i+1]) else 13 for i,e in enumerate(E)]
        assert prod(x+1 for x in cap)**2 >= 27**(n-1)
        b = [k*(i+3)% (k+1) for i,k in enumerate(cap)]
        w = [k-v for k,v in zip(cap,b)]+[0]
        for i,v in enumerate(b):
            w[i+1] += v
        assert min(w)>=0 and max(w)<=26 and sum(w)==sum(cap)
        for d in (1,2):
            delta = sum((c-k)*x**d for c,k,x in zip(w,cap+[0],S))
            assert 16**d*delta == (27**d-16**d)*sum(v*x**d for v,x in zip(b,S))
        assert (prod(x**c for x,c in zip(S,w))*16**sum(b)
                == prod(x**k for x,k in zip(S,cap))*27**sum(b))
    print("Weight transfers and conditional length bound PASS")


if __name__ == "__main__":
    from argparse import ArgumentParser
    from pathlib import Path
    parser = ArgumentParser()
    parser.add_argument("--certificate", type=Path, help="path to L36_certificate.json")
    args = parser.parse_args()
    bounds()
    first_order()
    switching_check()
    print("n, K, all 4-tuples, jump products, all products, (+,0,-), max gcd")
    results = [examples(t) for t in STARTS]
    assert results == [
        (54,19,395010,7315,61215,(13397,821,804),1422225),
        (55,18,424270,5985,55195,(12879,894,1249),129140163),
        (49,16,270725,3876,35853,(13359,1154,509),63241479),
        (55,14,424270,2380,30260,(12700,1366,956),3207454228431)]
    for row in results:
        print(row)
    print("Theory checks and four samples PASS")
    loc = Path(__file__).resolve().parent
    candidates = [loc/"L36_certificate.json",loc.parent/"L36"/"L36_certificate.json"]
    path = args.certificate or next((p for p in candidates if p.is_file()), None)
    if path is None:
        print("SKIP: 941 rows need --certificate L36_certificate.json")
    else:
        verify_941(path)
        print("L36 rows PASS")
