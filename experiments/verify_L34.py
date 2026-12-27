"""L34. Python 3.10+, standard library. Run python -B verify_L34.py

All certificates use integers or fractions. The two ratio tests share the
alphabet but do not use each other's transition rules. No floating point,
randomized test, or iteration cutoff is used for an infinite-path assertion.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Run without -O.")

D = {"P": 4, "Q": 6, "R": 9}
E = {i: 9 - d for i, d in D.items()}
LABEL = {d: i for i, d in D.items()}
BOUNDARY = (161, 183)
SHIFT = (16, 27)
LOCK = {
    (48, 103): ("RP", -15, "QQ"),
    (81, 103): ("QP", -6, "QQ"),
    (80, 113): ("RQ", -15, "PP"),
    (113, 135): ("QP", -10, "PP"),
}
SPECIAL = set(LOCK) | {SHIFT, BOUNDARY}


def replay(y, length):
    """Original ceil map, with no change of coordinates."""
    out = []
    for _ in range(length):
        z = (27 * y + 15) // 16
        d = 16 * z - 27 * y
        if d not in LABEL:
            break
        out.append(LABEL[d])
        y = z
    return "".join(out)


def core(a, b):
    """Close all reachable states, then delete sinks to a fixed point."""
    todo, g = [0], {}
    while todo:
        h = todo.pop()
        if h in g:
            continue
        # A safety guard is a hard failure, never proof by truncation.
        if len(g) >= 1000:
            raise ArithmeticError(("graph not certified", a, b))
        g[h] = {}
        for i, j in product(D, repeat=2):
            num = 27*h + b*E[i] - a*E[j]
            if num % 16 == 0:
                g[h][i+j] = num // 16
                todo.append(num // 16)
    assert all(v in g for row in g.values() for v in row.values())
    live = set(g)
    while True:
        keep = {h for h in live if any(v in live for v in g[h].values())}
        if keep == live:
            break
        live = keep
    return g, {h: {p: v for p, v in g[h].items() if v in live}
               for h in live}


def expected(a, b):
    if (a, b) == SHIFT:
        return {-E[i]: {i+j: -E[j] for j in D} for i in D}
    if (a, b) == BOUNDARY:
        return {0: {"RR": 0, "QP": -16}, -16: {"PQ": 0}}
    if (a, b) in LOCK:
        p, h, q = LOCK[a, b]
        return {0: {"RR": 0, p: h}, h: {q: h}}
    return {0: {"RR": 0}}


def residue_words(n):
    """Index ordinary starting residues via 16^n*y_n=27^n*y_0+A."""
    mod = 16**n
    inv = pow(27, -n, mod)
    words = {}
    for w in product(D, repeat=n):
        A = sum(27**(n-1-i)*16**i*D[j] for i, j in enumerate(w))
        y = -inv*A % mod
        assert replay(y, n) == "".join(w)
        words[(11*y + 9) % mod] = "".join(w)
    assert len(words) == 3**n
    return words


def finite_ratios(a, b, words, mod):
    """Z1=a*t, Z2=b*t. Make the first factor odd to recover t."""
    x, y = (a, b) if a % 2 else (b, a)
    mult = y * pow(x, -1, mod) % mod
    return any((w := words.get(z*mult % mod)) is not None
               and (v[0], w[0]) != ("R", "R") for z, v in words.items())


def ratio_checks():
    pairs = [(a, b) for b in range(2, 184) for a in range(1, b)
             if (b-a) % 11 == 0 and gcd(a, b) == 1]
    sizes, locks = [], set()
    by_length = Counter()
    for a, b in pairs:
        g, live = core(a, b)
        sizes.append(len(g))
        assert live == expected(a, b), (a, b, live)
        if len(live) > 1:
            locks.add((a, b))
        current = {v for e, v in g[0].items() if e != "RR"}
        k = 0
        while current and k < 7:
            current = {v for h in current for v in g[h].values()}
            k += 1
        by_length[k] += 1
    assert (len(pairs), sum(sizes), max(sizes)) == (854, 1234, 22)
    assert by_length == {0: 741, 1: 76, 2: 16, 3: 9, 4: 2, 5: 1, 6: 3, 7: 6}
    table = residue_words(7)
    direct = {(a, b) for a, b in pairs if finite_ratios(a, b, table, 16**7)}
    assert direct == locks == SPECIAL
    print("ratios:", len(pairs), "reachable states:", sum(sizes),
          "largest:", max(sizes), "direct 7-block test:", sorted(direct))


def template(pattern):
    """0 is a single R/R, 1 is the two-step tile QP/PQ."""
    left = "".join("R" if i == "0" else "QP" for i in pattern)
    right = "".join("R" if i == "0" else "PQ" for i in pattern)
    bits = "".join("0" if i == "0" else "10" for i in pattern)
    return left, right, bits


def required_t(bits):
    mod = 16**len(bits)
    return sum(11*16**i*pow(27, -i-2, mod)
               for i, e in enumerate(bits) if e == "1") % mod


def positive_t(bits):
    m = 16**len(bits)
    t = required_t(bits)
    t += m * ((6-t)*pow(m, -1, 11) % 11)
    assert 0 < t < 11*m and t % 11 == 6
    return t


def pair_check(pattern):
    l, r, bits = template(pattern)
    t = positive_t(bits)
    a, b = BOUNDARY
    y, z = (a*t-9)//11, (b*t-9)//11
    assert y > 0 and (11*y+9, 11*z+9) == (a*t, b*t)
    assert replay(y, len(l)) == l and replay(z, len(r)) == r
    s = 27*t
    for e in map(int, bits):
        assert s % 11 == 8 and s % 16 == e
        assert (27*s-11*e) % 16 == 0
        n = (s-8)//11
        s = (27*s-11*e)//16
        assert (s-8)//11 == (27*n+15)//16
        assert 16*((s-8)//11) - 27*n == 8-e
    return t, y, z, l, r


def lift_exponent(base, initial, target, n):
    """Given base=27^20, lift initial*base^s=target mod 16^n."""
    assert (base-1) % 16 == 0 and (base-1) % 32
    assert (initial-target) % 16 == 0 and initial % 2
    s = 0
    for k in range(1, n):
        mod = 16**(k+1)
        vals = [s + j*16**(k-1) for j in range(16)]
        good = [v for v in vals if (initial*pow(base, v, mod)-target) % mod == 0]
        assert len(good) == 1
        s = good[0]
    return s


def suffix(u, m, k):
    mod = 16**k
    y = ((42+11*u)*pow(27, m, mod)-9) * pow(11, -1, mod) % mod
    return replay(y, k)


def tile_checks():
    count = twins = 0
    for k in range(1, 11):
        for letters in product("01", repeat=k):
            w = "".join(letters)
            pair_check(w)
            count += 1
            if w[0] == "1" and k <= 8:
                l, r, bits = template(w)
                n = len(bits)
                exp = lift_exponent(27**20, 17*27**15, required_t(bits), n)
                m = 15 + 20*exp
                assert suffix(245, m, n) == l and suffix(279, m, n) == r
                twins += 1
    assert 42+11*245 == 161*17 and 42+11*279 == 183*17
    assert pow(729, -1, 256)*11 % 256 == 131
    print("tile CRT checks:", count, "simultaneous C lifts:", twins)
    example = pair_check("101")
    assert example == (2364291, 34604622, 39333204, "QPRQP", "PQRPQ")
    for y, last, d in [(example[1], 473536024, 8), (example[2], 538242810, 2)]:
        for _ in range(5):
            y = (27*y+15)//16
        assert y == last and -27*y % 16 == d and d not in LABEL
    print("example t,y,z,left,right:", example)
    a, b = F(317,473), F(344,473)
    assert b == F(8,11) and b-a == F(27,473)
    assert 6 < 27*a-16*b < 7 and 8 < 27*b-16*a < 9
    assert 16*(b-a)/27 == F(16,473) < F(1,27)
    assert F(1,27)/(1-F(16,27)**2) == b-a
    assert (27*(b-a)-1)/16 == F(16,473)
    print("real interval:", a, b, "width:", b-a)


def single_checks():
    count = 0
    for k in range(7):
        for word in product(D, repeat=k):
            w = "P" + "".join(word)
            mod = 16**len(w)
            A = sum(27**(len(w)-1-i)*16**i*D[j] for i, j in enumerate(w))
            Z = (9 - 11*pow(27, -len(w), mod)*A) % mod
            exp = lift_exponent(27**20, 53, Z, len(w))
            m = 20*(exp or 16**k)
            assert suffix(1, m, len(w)) == w
            count += 1
    print("single C lifts:", count)


def least_m(k):
    return 20*((16**(k-1)-1)//15)


def c_checks():
    # Full-period test for k=5. Tabulate all suffix start residues, then
    # classify by 27^m with m=5,10,... ; one exact period suffices.
    k = 5
    mod = 16**k
    good = residue_words(k)
    hits = Counter()
    witnesses = []
    z, jump = 1, pow(27, 5, mod)
    for i in range(1, mod//4+1):
        z = z*jump % mod
        assert (z == 1) == (i == mod//4)
        ok = [u for u in range(1,28) if (42+11*u)*z % mod in good]
        hits[len(ok)] += 1
        if len(ok) >= 2:
            assert ok == [18,27]
            witnesses.append(i*5)
    assert len(witnesses) == 3 and min(witnesses) == least_m(k)
    assert (suffix(1, 14740, 5), suffix(18, 14740, 5)) == ("PQPQ","RPPR")
    print("C period:", mod//4, "histogram:", sorted(hits.items()),
          "double witnesses m:", witnesses)
    g, _ = core(80,113)
    assert g[0] == {"RP": -25, "RQ": -15, "RR": 0}
    assert g[-15] == {"PP": -15, "PQ": -5, "PR": 10}
    assert all(not g[h] for h in (-5, 10, -46, -36, -21))
    assert set(g[-25].values()) == {-46,-36,-21}
    assert {(13*pow(11,i,16)) % 16 for i in range(4)} == {5,7,13,15}
    for k in range(3, 70):
        m = least_m(k)
        assert suffix(18,m,k) == "R"+"P"*(k-1)
        assert suffix(27,m,k) == "Q"+"P"*(k-1)
        assert len(suffix(27,least_m(k-1),k)) < k
    for m in range(5,105,5):
        for u in (0,1,2,18,27,245,279):
            y = ((42+11*u)*16**m-9)//11
            assert 11*y+9 == (42+11*u)*16**m
            assert replay(y,m+8) == "R"*m + suffix(u,m,8)
    print("pair least m (k=3..7):", [least_m(i) for i in range(3,8)])


if __name__ == "__main__":
    ratio_checks()
    tile_checks()
    single_checks()
    c_checks()
    print("All finite checks passed.")
