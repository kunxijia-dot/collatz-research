"""L49. Pure Python 3.10+. Run: python -B verify_L49.py
Use --numbers to print all integer constants. No external input files needed.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import chain, product
from math import gcd
from sys import argv

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

S = '6'
W = '494996646466469994644'
D = '469'
TABLE = dict(zip((i+j for i in D for j in D), '499466644'))
P = 9775098383
ORDER = 4887549191
LIMIT = 145


def output(w):
    return ''.join(TABLE[a+b] for a, b in zip(w, w[1:]+S))


def expand(q):
    return q.replace('S', S).replace('W', W)


def C(w, c=0):
    z = 0
    for i, d in enumerate(w):
        z = 27*z + ((int(d)-c) << (4*i))
    return z


def data(q):
    w = expand(q)
    n = len(w)
    return n, 27**n-16**n, C(w), C(output(w))


def names(seq):
    return 'W'.join('S'*i for i in seq)


A = C(W, 6)
CASES = [
    (names([1, 0, 2, 1, 1, 3, 10]), names([5, 6, 4, 17, 5, 1])),
    (names([1, 0, 2, 1, 0, 1, 14]), names([5, 16, 16, 1, 10])),
]
assert A == 337931722804036685601070 == P*34570672290290


def prime_factors(n):
    d = 2
    while d*d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        yield n


def order_test():
    assert list(prime_factors(P)) == [P]
    step = 27 * pow(16, -1, P) % P
    assert pow(step, ORDER, P) == 1
    assert all(pow(step, ORDER//q, P) != 1 for q in prime_factors(ORDER))


def old_table():
    # L44 normalized images: V of length 21 with final digit unequal to c,
    # positive offset, modulo 11 condition, P dividing the offset.
    rows = []
    for c in (4, 6, 9):
        groups = defaultdict(list)
        target = P * (c*A*pow(6*P, -1, 11) % 11)
        for letters in product(D, repeat=10):
            v = ''.join(letters)
            left = C(v, c)*27**11
            groups[left % (11*P)].append((left, v))
        for letters in product(D, repeat=11):
            if int(letters[-1]) == c:
                continue
            v = ''.join(letters)
            right = C(v, c)*16**10
            for left, u in groups.get((target-right) % (11*P), ()):
                if left+right > 0:
                    rows.append((c, u+v, left+right))
    print("L44 normalized rows:", rows)
    assert rows == [(6, W, A)]


def signatures(prefix, limit):
    # z = C(output(w))/27**n, where the following digit is 6.
    # Appending W changes the last output by -2 or -5.
    x = 16*pow(27, -1, P) % P
    xp = [pow(x, i, P) for i in range(limit+1)]
    inv = [None]+[pow(1-xp[n], -1, P) for n in range(1, limit+1)]
    dw = C(output(W))*pow(27, -21, P) % P
    valS = int(TABLE['66'])*pow(27, -1, P) % P
    valW = [(dw-v*pow(16, -1, P)) % P for v in [2, 5]]
    n, _, _, v = data(prefix)

    def walk(w, n, z):
        yield z*inv[n] % P, w, n
        if n < limit:
            yield from walk(w+'S', n+1, (z+xp[n]*valS) % P)
        if n+21 <= limit:
            yield from walk(w+'W', n+21, (z+xp[n]*valW[w[-1]=='W']) % P)

    yield from walk(prefix, n, v*pow(27, -n, P) % P)


def slope(l, r):
    n, t, u, v = data(l)
    m, T, U, V = data(r)
    # The two input periodic values differ even modulo 16^2 (after S).
    assert u*T != U*t
    th = Fraction(v*T-V*t, u*T-U*t)
    a, b = th.numerator, th.denominator
    H = Fraction(a*u-b*v, t)
    assert H == Fraction(a*U-b*V, T)
    return a, b, H


def search():
    # Only the left side is stored. A key may have several preimages.
    groups = defaultdict(list)
    left, right, hits = Counter(), Counter(), Counter()
    for k, w, n in signatures('SWW', LIMIT):
        groups[k].append(w)
        left[n] += 1
    special = 'SSSSSW'
    m, T, _, V = data(special)
    singleton = (V*pow(T, -1, P) % P, special, m)
    found = []
    for k, r, m in chain([singleton], signatures('SSSSSWS', LIMIT)):
        right[m] += 1
        for l in groups.get(k, ()):
            n, t, u, v = data(l)
            _, T, U, V = data(r)
            assert (v-k*t) % P == (V-k*T) % P == 0
            assert (11*u-6*t) % P == (11*U-6*T) % P == 0
            a, b, H = slope(l, r)
            hits[max(m, n)] += 1
            if H.denominator == 1:
                assert 0 < a < b and b % P != 0
                found.append((l, r))
    # Count the search space a second way, by prefix lengths only.
    ways = [1]*21
    for _ in range(21, LIMIT+1):
        ways.append(ways[-1]+ways[-21])
    assert left == Counter({n: ways[n-43] for n in range(43, LIMIT+1)})
    assert right == Counter({26: 1, **{n: ways[n-27] for n in range(27, LIMIT+1)}})
    for cap in (143, 144, 145):
        print("cap / left / right / matched / integral:",
              cap, *(sum(v for n, v in cnt.items() if n <= cap)
                     for cnt in (left, right, hits)),
              sum(max(len(expand(l)), len(expand(r))) <= cap for l, r in found))
    print("matched by maximum length:", sorted(hits.items()))
    assert sum(hits.values()) == 21 and sorted(found) == sorted(CASES)
    # Check incremental residues against literal, shorter enumerations.
    for prefix in ('SWW', 'SSSSSWS'):
        for k, w, n in signatures(prefix, 81):
            nn, den, _, ce = data(w)
            assert nn == n and ce % P == (k*den) % P


def reachable(a, b, H):
    # State at the last digit of a block, before its output is consumed.
    root = (H, '6')
    todo = [root]
    graph = {}
    while todo:
        s = todo.pop()
        if s in graph:
            continue
        assert len(graph) < 1000  # fail on unexpected growth, never truncate
        h, last = s
        graph[s] = set()
        for tail in (S, W):
            w = last+tail
            g = len(tail)
            h2, rem = divmod(27**g*h + b*C(output(w)[:-1])-a*C(w[:-1]), 16**g)
            if not rem and 4*a-9*b <= 11*h2 <= 9*a-4*b:
                q = (h2, tail[-1])
                graph[s].add(q)
                todo.append(q)
    initial = len(graph)
    while True:
        nodes = {s for s, targets in graph.items() if targets}
        new = {s: graph[s] & nodes for s in nodes}
        if new == graph:
            break
        graph = new
    assert len(graph[root]) == 2
    assert all(len(edges) == 1 for s, edges in graph.items() if s != root)
    cycles = set()
    visited = {root}
    for s in graph[root]:
        path = [root]
        while s != root:
            assert s not in path
            path.append(s)
            visited.add(s)
            s, = graph[s]
        cycles.add(''.join('S' if d == '6' else 'W' for _, d in path))
    assert visited == set(graph)
    return initial, len(graph), cycles

def crt(r, m, s, n):
    # Merge compatible congruences, allowing a nontrivial gcd.
    g = gcd(m, n)
    assert (s-r) % g == 0
    t = (s-r)//g * pow(m//g, -1, n//g) % (n//g)
    return (r+m*t) % (m*(n//g)), m*(n//g)


def replays(l, r, a, b, H, residue):
    count = 0
    for seq in product((l, r), repeat=4):
        digits = expand(''.join(seq))
        n = len(digits)
        # Recover the input residue by undoing each step, with one extra 6.
        m = 16**(n+1)
        t = 0
        inv = pow(27, -1, m)
        for d in reversed(digits+S):
            t = (16*t-int(d))*inv % m
        # Use two test values of Y mod P, both nonzero. No legal predecessor.
        for y_mod_p in (1, P-1):
            y, mod = crt(t, m, residue, b)
            y, mod = crt(y, mod, 2, 27)
            y, mod = crt(y, mod, (y_mod_p-6)*pow(11, -1, P) % P, P)
            z, rem = divmod(a*y+H, b)
            assert rem == 0 and 0 < z < y
            assert y % 27 == 2 and 16*y % 27 not in (4, 6, 9)
            assert gcd(11*y+6, A) == A//P
            assert (11*y+6) % P == y_mod_p
            for w in seq:
                digits_w = expand(w)
                for d, e in zip(digits_w, output(digits_w)):
                    yy, zz = (27*y+15)//16, (27*z+15)//16
                    assert (16*yy-27*y, 16*zz-27*z) == (int(d), int(e))
                    y, z = yy, zz
                assert b*z-a*y == H and gcd(11*y+6, A) == A//P
            assert 16*((27*y+15)//16)-27*y == 6
            count += 1
    assert count == 32
    return count


def certificate(i, l, r):
    a, b, frac = slope(l, r)
    H = int(frac)
    assert frac == H and -a < H < 0 and gcd(a, b) == 1
    y0 = -H*pow(a, -1, b) % b
    n, d, u, v = data(l)
    m, e, U, V = data(r)
    key = v*pow(d, -1, P) % P
    assert (u*e-U*d) % P == (v*e-V*d) % P == 0
    assert (u*e-U*d) % P**2 and (v*e-V*d) % P**2
    assert (n, m, key, b.bit_length()) == [
        (144, 143, 9194000869, 1300), (145, 132, 6962357109, 1210)][i]
    assert b % 32 == 16 and gcd(b, 27*P) == 1
    assert 3785*b < 10000*a < 3788*b
    assert gcd(A, b) == gcd(A, 11*y0+6) == A//P and y0 % 16 == 14
    assert (a*y0+H) % b == 0
    for w in (l, r):
        # Independent homogeneous expansion of the intercept, one digit at a time.
        inp = expand(w)
        t = H
        scale = 1
        for digit, e_digit in zip(inp, output(inp)):
            t = 27*t + (b*int(e_digit)-a*int(digit))*scale
            scale *= 16
        assert t == H*scale
    raw, live, cycles = reachable(a, b, H)
    assert (raw, live) == [(424, 65), (465, 66)][i] and cycles == {l, r}
    number = replays(l, r, a, b, H, y0)
    print("case", i+1, "lengths", n, m, "theta", a/b, "key", key)
    print("states", raw, live, "replays", number, "a,b,H mod P", a % P, b % P, H % P)
    print("excluded parameter mod P", -(11*y0+6)*pow(11*b, -1, P) % P)
    print("parameter for y=2 mod 27", (2-y0)*pow(b, -1, 27) % 27)
    if '--numbers' in argv:
        print('a =', a, '\nb =', b, '\nH =', H, '\nr =', y0)



def reverse_keys(prefix, limit):
    """Prepend blocks to the suffix, then attach the whole fixed prefix."""
    base = expand(prefix)
    alphabet = (S, W, base)
    E = {}
    front = {}
    for block in alphabet:
        front[block] = pow(16, len(block), P)
        for d in '46':
            E[block, d] = C(output(block+d)[:-1]) % P
    pow27 = [pow(27, i, P) for i in range(limit+1)]
    inv = [0]+[pow(pow27[n]-pow(16, n, P), -1, P) for n in range(1, limit+1)]
    def build(w, n, z, first):
        m = len(base)+n
        value = (E[base, first]*pow27[n]+front[base]*z) % P
        yield value*inv[m] % P, prefix+w
        for name, block in (('S', S), ('W', W)):
            if m+len(block) <= limit:
                new = (E[block, first]*pow27[n]+front[block]*z) % P
                yield from build(name+w, n+len(block), new, block[0])
    yield from build('', 0, 0, '6')


def cross_check():
    # Iterate over all 1,342,340 non-singleton search entries in both directions.
    # Batch by first two suffix symbols to cap memory usage.
    for prefix in ('SWW', 'SSSSSWS'):
        for x, y in product('SW', repeat=2):
            part = prefix+x+y
            vals = {w: k for k, w in reverse_keys(part, LIMIT)}
            for k, w, n in signatures(prefix, LIMIT):
                if w.startswith(part):
                    assert vals.pop(w) == k
            assert not vals
        # The length-0 and length-1 suffixes not covered by the previous loop.
        for addition in ('', 'S', 'W'):
            w = prefix+addition
            k, = [v for v, word, _n in signatures(prefix, len(expand(w))) if word == w]
            _, den, _, cy = data(w)
            assert (k*den-cy) % P == 0
    print('Backward construction of signatures passed.')


if __name__ == '__main__':
    order_test()
    for i, (l, r) in enumerate(CASES):
        certificate(i, l, r)
    search()
    old_table()
    if "--cross-check" in argv:
        cross_check()
    print("All finite checks passed.")
