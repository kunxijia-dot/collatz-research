"""L51. Python 3.10+, standard library. Use python -B verify_L51.py.
Add --numbers for exact coefficients. Both certificates are embedded.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, gcd, lcm
from sys import argv

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


S = '6'
W = '494996646466469994644'
DIGITS = '469'
P = 9775098383
TABLE = dict(zip((a+b for a in DIGITS for b in DIGITS), '499466644'))


def word(gaps):
    return W.join(S*k for k in gaps)


def C(w):
    v = 0
    for j, d in enumerate(w):
        v = v*27+int(d)*16**j
    return v


def D(w):
    return 27**len(w)-16**len(w)


def image(w):
    return ''.join(TABLE[a+b] for a, b in zip(w, w[1:]+S))


A = C(W)-6*(D(W)//11)
L = A//(2*P)
assert A == 337931722804036685601070 and L == 17285336145145
CASES = [
    (word([1, 0, 2, 1, 1, 3, 10]), word([5, 6, 4, 17, 5, 1])),
    (word([1, 0, 2, 1, 0, 1, 14]), word([5, 16, 16, 1, 10])),
]

# The single 0 at index 1 is a placeholder, always filled before output.
CERTS = [
    (5,
     '604464644444644646446446446444464464646446464464464644644466996969949966946446496444944996966499966669699496694444969699994446966469466469946669',
     '40964644464444646446464464446444464646446464464464646449964694669449699666969466444469444949499699466499499946994664466994469944464666646964666'),
    (19,
     '604464644444644646446446446444464464646446464464464644664666446999966964649946646996444649966469696646699499999644964669469664969694964494464646',
     '40964644464444646446464464446444464646446464464464646446964444669446464944666646949699944499669966694499496469496646996649969966446669494444669'),
]
OLD = [L*1723*20051, L*68257421, L*499596653]
Q0 = 1723*68257421
U, V = CASES[0]
u, v, d, e = C(U), C(V), D(U), D(V)
X = u*e-v*d
a, b = F(C(image(U))*e-C(image(V))*d, X).as_integer_ratio()
H, rem = divmod(a*u-b*C(image(U)), d)
assert rem == 0 and H*e == a*v-b*C(image(V))
B = b//16
r = -H*pow(a, -1, B) % B
assert X == 32*27*11*P*B and b == 16*B
assert gcd(B, 66*P) == 1 and b % 32 == 16 and (14*a+H) % 16 == 0


def val(x, p):
    assert x != 0
    def power(t):
        k = 0
        while t % p == 0:
            k += 1
            t //= p
        return k
    return power(x.numerator)-power(x.denominator)


def strip23(q):
    for p in (2, 3):
        while q % p == 0:
            q //= p
    return q


def pending(q):
    return F(16*q, 27**2)


def fill(template, q):
    return template[0]+str(q)+template[2:]


def affine(T, Wout):
    for w, g in ((T, len(U)), (Wout, len(V))):
        assert len(w) == g and w.index('0') == 1 and w.count('0') == 1
        assert set(w)-{'0'} <= set(DIGITS)
    f = C(T)+16**len(U)*pending(6)
    g = C(Wout)+16**len(V)*pending(9)
    return (f*e-g*d)/X, (f*v-g*u)/X


def check_rule(ell, T, Wout):
    Q = ell*Q0
    assert B % Q == 0 and all(old % Q for old in OLD)
    R = B//Q
    s, h = affine(T, Wout)
    J, den = s.as_integer_ratio()
    K = h*den
    assert den == 16*3**8*R and K.denominator == 1
    K = int(K)
    assert 0 < s < 1 and (val(s, 2), val(s, 3)) == (-4, -8)
    assert strip23(den) == R and gcd(J, den) == 1
    assert (J*r+K) % R == 0 and (14*J+K) % 16 == 0
    assert s*F(27, 16)**22 < 1 < s*F(27, 16)**23
    # Recheck actual edges digit by digit for both predecessors and the start.
    for q in (4, 6, 9):
        for W0, out, q1 in ((U, T, 6), (V, Wout, 9)):
            shift = K-den*pending(q)
            assert shift.denominator == 1
            numerator, scale = int(shift), 1
            for x, z in zip(W0, fill(out, q)):
                numerator = 27*numerator+(den*int(z)-J*int(x))*scale
                scale *= 16
            assert numerator == scale*(K-den*pending(q1))
    wanted = (int(den*pending(4))-K)*pow(J, -1, den) % den
    assert wanted % R == r % R and wanted % 16 == 14
    assert wanted % 6561 == 4920 and (16*wanted) % 27 == 15
    print('Q', Q, 'bits(R)', R.bit_length(), 's', float(s),
          'after 3', float(s*F(27, 16)**3), 'after 22', float(s*F(27, 16)**22))
    if '--numbers' in argv:
        print('J =', J, '\nD =', den, '\nK =', K, '\nr mod R =', r % R)
    return Q, R, s, h


def crt(x, mod, y, other):
    assert gcd(mod, other) == 1
    return x + mod*((y-x)*pow(mod, -1, other) % other), mod*other


def play(x, digits):
    for ch in digits:
        nxt = (27*x+15)//16
        assert 16*nxt-27*x == int(ch)
        x = nxt
    return x


def tests(ell, T, Wout):
    Q, R, s, h = check_rule(ell, T, Wout)
    count = 0
    for bits in product((0, 1), repeat=4):
        w = ''.join(CASES[0][bit] for bit in bits)+S
        m = 16**len(w)
        raw = -C(w)*pow(27, -len(w), m) % m
        # A start at residue 2 mod 27, a direct start, and a 19-step delay.
        for mode in ('trim', 'direct', 'delay'):
            y, md = crt(raw, m, (r+R) % B, B)
            y, md = crt(y, md, (1-6)*pow(11, -1, P) % P, P)
            if mode == 'delay':
                head = ('469'*7)[:19]
                modulus = 27**19
                y, md = crt(y, md, C(head)*pow(16, -19, modulus) % modulus, modulus)
                seed, rem = divmod(16**19*y-C(head), modulus)
                assert rem == 0 and play(seed, head) == y
            else:
                x, k = (2, 27) if mode == 'trim' else (4920, 6561)
                y, md = crt(y, md, x, k)
                seed = y
                assert 16*y % 27 not in (4, 6, 9)
            assert (11*y+6) % P == 1
            assert F(a*y+H, b).denominator == Q
            assert B//gcd(B, y-r) == Q
            assert all(old % Q for old in OLD)
            z0 = s*y+h-pending(4)
            if mode == 'trim':
                assert z0.denominator == 3**8
            if mode == 'direct':
                assert z0.denominator == 1
            prior = 4
            for j, bit in enumerate(bits):
                inp = CASES[0][bit]
                out = fill((T, Wout)[bit], prior)
                if j == 0:
                    cut = 0 if mode == 'direct' else 3
                    start = (27**cut*z0+C(out[:cut]))/16**cut
                    assert start.denominator == 1 and 0 < start < seed
                    z = int(start)
                    out = out[cut:]
                z = play(z, out)
                y = play(y, inp)
                prior = (6, 9)[bit]
                assert z == s*y+h-pending(prior)
                assert F(a*y+H, b).denominator == Q
            assert play(y, S) > y
            count += 1
    return count


def union_size(Qs):
    assert all(B % q == 0 for q in Qs)
    return sum((-1)**(i-1)*sum(gcd(*g) for g in combinations(Qs, i))
               for i in range(1, len(Qs)+1))


def masks(n, m):
    # Tiny instances only. Enumerate all order ideals by the gaps themselves.
    bound = (n-1)*(m-1)
    gaps = [i for i in range(bound) if all((i-j*n) % m for j in range(i//n+1))]
    for bits in product((0, 1), repeat=len(gaps)):
        mask = {g for g, b0 in zip(gaps, bits) if b0}
        if all(x < t or x-t in mask for x in mask for t in (n, m)):
            yield mask


def positions(mask, n):
    return (set(range(n)) | {x+n for x in mask})-mask


def small_checks():
    # Verify the finite-set update, periodic placement, and small cases of the count.
    for n, m in [(2, 3), (3, 5), (4, 5), (5, 7)]:
        total = 0
        for mask in masks(n, m):
            total += 1
            assert all(len(positions(mask, g)) == g for g in (n, m))
            for seq in product((n, m), repeat=4):
                covered = set(mask)
                j = 0
                for g in seq:
                    pos = {j+x for x in positions(mask, g)}
                    assert covered.isdisjoint(pos)
                    covered.update(pos)
                    j += g
                    assert covered == set(range(j)) | {j+x for x in mask}
        assert total == comb(n+m, n)//(n+m)
    for i, (U0, V0) in enumerate(CASES):
        n, m = len(U0), len(V0)
        X0 = C(U0)*D(V0)-C(V0)*D(U0)
        assert gcd(n, m) == 1 and gcd(D(U0), D(V0)) == 11
        assert (val(X0, 2), val(X0, 3), val(X0, 11)) == (5, (3, 30)[i], 1)
        print('lengths', n, m, 'window bound', (n-1)*(m-1),
              'normalized mask count', comb(n+m, n)//(n+m))


def mask_sieve(lag):
    """Exhaust normalized slopes with zero or one pending digit at position 1."""
    from bisect import bisect_left, bisect_right
    N = len(U)+len(V)
    zmax = N+lag-1
    D0 = 32*27**(1+lag)*4085
    scale, rem = divmod(X*27**lag, D0)
    assert rem==0 and gcd(scale, 6)==1
    bound = 9*d*e*D0//(11*X)
    nz = (-5, -3, -2, 2, 3, 5)
    delta = (0,)+nz
    allowed = {z % 16: z for z in delta}
    depth = 8 if lag else 7
    M3 = 27**depth
    M2 = 16**depth
    big = 16**40
    coeff = scale*pow(27, -zmax, big)%big
    def part(rev):
        mod = M3 if rev else M2
        mult = pow(scale, -1, mod)
        if not rev:
            mult = mult*pow(M3, -1, mod)%mod
        values = [0]
        for t in range(depth):
            r = zmax-t if rev else t
            term = mult*pow(16, r, mod)*pow(27, zmax-r, mod)%mod
            options = delta
            if r==0 or (lag and r==zmax):options = nz
            if lag and r in (1,N):options = (0,)
            values = [(v+k*term)%mod for v in values for k in options]
        return values
    end = part(True)
    front = sorted(part(False))
    assert len(set(end))==len(end) and len(set(front))==len(front)
    t = pow(M3, -1, M2)
    survivors=set()
    hist = [0]*41
    for a0 in end:
        shift = a0*t%M2
        maxk = (bound-a0)//M3
        assert maxk<M2
        ix = bisect_left(front,shift)
        iy = bisect_right(front,shift+maxk)
        choices=front[ix:iy]
        if shift+maxk>=M2:
            choices+=front[:bisect_right(front,shift+maxk-M2)]
        for y in choices:
            j = a0+M3*((y-shift)%M2)
            assert 0<j<=bound
            z=j*coeff%big
            for r in range(40):
                p0=allowed.get(z%16)
                if p0 is None:
                    hist[r]+=1
                    break
                z=27*((z-p0)//16)
            else:
                hist[40]+=1
                survivors.add(F(j,D0))
    print("depth, L, bound, suffixes, prefixes, joined, survivors:",
          depth, lag, bound, len(end), len(front), sum(hist), sorted(survivors), flush=True)
    assert survivors == (set() if lag else {F(27, 16)})
    return survivors


if __name__ == '__main__':
    count = sum(tests(*case) for case in CERTS)
    new = union_size(OLD+[Q0*5, Q0*19])-union_size(OLD)
    assert new == 2703403376520 == 23*(1723-1)*(68257421-1)
    assert count == 96
    small_checks()
    if '--quick' not in argv:
        mask_sieve(0)
        mask_sieve(2)
    print('PASS: additional classes', new, 'finite replays', count)
