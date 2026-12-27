"""L31 finite audit. Python 3.10+, standard library. Run python -B verify_L31.py.
No asymptotic result, spectral inequality, or priority claim is certified.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import log
from random import Random
from cmath import exp, pi

D = (4, 6, 9)
SHIFTED = (-11, -9, -6)
ALPHA = log(3)/log(16)


def shell(y):
    assert y >= 1
    return ((y-1).bit_length()+3)//4


def representative(w):
    a, q = 0, 1
    for d in w:
        a = 27*a + d*q
        q *= 16
    p = 27**len(w)
    r = (-a*pow(p, -1, q)) % q or q
    assert (r*p + a) % q == 0
    return r, ((r*p + a)//q) % p


def run(y, n, digits):
    ans = []
    for _ in range(n):
        candidates = [d for d in digits if (27*y+d) % 16 == 0]
        assert len(candidates) <= 1
        if not candidates:
            return None
        d, = candidates
        ans.append(d)
        y = (27*y+d)//16
    return tuple(ans), y


def independent(n):
    p, q = 27**n, 16**n
    shift_r, shift_s = 15*pow(11, -1, q) % q, 15*pow(11, -1, p) % p
    distinct = [set() for _ in range(4)]
    for w in product(D, repeat=n):
        v = tuple(d-15 for d in w)
        r, s = representative(w)
        t, u = representative(v)
        assert (t-r) % q == shift_r and (u-s) % p == shift_s
        for val, seen in zip((r, s, t, u), distinct):
            assert val not in seen
            seen.add(val)
        for y, end, alphabet, word in ((r, s, D, w), (t, u, SHIFTED, v)):
            output, yn = run(y, n, alphabet)
            assert word == output and yn % p == end
        if w == (4,)*n:
            assert (11*r+4) % q == 0 and t == 1 and u == 1
    assert all(len(seen) == 3**n for seen in distinct)
    return tuple(Counter(shell(y) for y in seen) for seen in distinct[::2])


def small_starts(limit, levels):
    # Independent direct scan through every start, with a monotone active list.
    for alphabet, shift in [(D, 0), (SHIFTED, 15)]:
        ys = list(range(1, limit+1))
        for n in range(1, levels+1):
            ys = [y for y in ys if run(y, n, alphabet) is not None]
            if n <= 7:
                q = 16**n
                vals = {representative(w)[0] for w in product(alphabet, repeat=n)}
                assert set(ys) == {y for r in vals for y in range(r, limit+1, q)}
            if n >= 5:
                assert (1 in ys) == bool(shift)
        print("Scan", alphabet, "limit", limit, "depth", levels, "survivors", len(ys))


def enumerate_tree(depth):
    # At level n the state is (start r modulo 16^n, its actual endpoint).
    # Lift r by 16^n*j. The endpoint then increases by 27^n*j.
    p = [27**n for n in range(depth+1)]
    q = [16**n for n in range(depth+1)]
    shifts = [15*pow(11, -1, x) % x for x in q]
    inv = [pow(x, -1, 16) for x in p]
    hist = [[Counter() for _ in range(depth+1)] for _ in range(2)]
    mins = [[q[n]+1 for n in range(depth+1)] for _ in range(2)]
    smooth = [[0.]*(depth+1) for _ in range(2)]

    def dfs(n, r, end):
        if n == depth:
            return
        m = n+1
        for d in D:
            j = (-(27*end+d)*inv[m]) % 16
            x = r+j*q[n]
            b = 27*(end+j*p[n])+d
            assert b % 16 == 0 and 1 <= x < q[m]
            shifted = (x+shifts[m]) % q[m]
            assert shifted > 0
            for a, y in enumerate((x, shifted)):
                k = shell(y)
                assert 0 <= k <= m
                hist[a][m][k] += 1
                if y < mins[a][m]:
                    mins[a][m] = y
                smooth[a][m] += y**(-ALPHA)
            dfs(m, x, b//16)
    dfs(0, 0, 0)
    return hist, mins, smooth


def check_phases():
    # Full complex Fourier inversion (numerical only) with a positive and
    # negative control. Reduce each numerator modulo Q before exponentiating.
    for n in range(1, 4):
        Q = 16**n
        b = 15*pow(11, -1, Q) % Q
        roots = [exp(2j*pi*t/Q) for t in range(Q)]
        coeff = [16**j*pow(27, -j-1, Q) % Q for j in range(n)]
        reconstructed = [0j, 0j]
        total_variation = 0.
        for h in range(Q):
            kernel = sum(roots[(-h*r)%Q]/3**shell(r)
                         for r in range(1,16**(n//2)+1))/Q
            atom = kernel
            for c in coeff:
                atom *= sum(roots[(-h*d*c)%Q] for d in D)
            reconstructed[0] += atom
            reconstructed[1] += atom*roots[h*b % Q]
            total_variation += abs(atom)
        for a, digits in enumerate((D, SHIFTED)):
            direct = sum(F(1,3**shell(y)) for y in range(1,16**(n//2)+1)
                         if run(y,n,digits) is not None)
            assert abs(reconstructed[a]-float(direct)) < 1e-10
        assert total_variation >= 1-1e-10
        print("Fourier replay", n, "low masses", *(round(x.real,7)
              for x in reconstructed), "absolute sum", round(total_variation,7))


def checks():
    assert F(15, 16)/(1-F(3, 16)) == F(15, 13)
    for i in range(50):
        assert shell(16**i) == i and shell(16**i+1) == i+1
    # Check the inequality for the number of struck diagonal labels.
    rng = Random(3112)
    for _ in range(200):
        size = rng.randrange(2, 128)
        b = rng.randrange(6)
        q = rng.randrange(1, 7)
        err = {}
        for _ in range(rng.randrange(size)):
            err[tuple(rng.randrange(size) for _ in range(3))] = rng.choice([-3,-1,1,2])
        lost = {i for i,j,k in err}
        assert len(lost) <= sum(c*c for c in err.values())
        assert all(i in lost for i,j,k in err)
        # Y = Z + G + L, with restricted L=0 and restricted Z integral.
        for i in range(size):
            idx = (i,i,i)
            G = rng.randint(-7,7)*2**q
            L = F(err.get(idx,0), 2**b)
            Z = 1-G-L
            if i not in lost:
                assert Z.denominator == 1 and int(Z) % (2**q) == 1
    print("PASS shell edges, geometric sum and 200 deletion tests")


def main(depth=13):
    if not __debug__:
        raise RuntimeError("Please enable assertions")
    checks()
    check_phases()
    small_starts(65536, depth)
    hist, mins, smooth = enumerate_tree(depth)
    for n in range(1, min(depth,9)+1):
        assert independent(n) == (hist[0][n], hist[1][n])
    print("PASS direct reconstruction of both endpoints and alphabets through depth 9")
    print("N model count minimum M_N W_N low_M low_W smooth_Z (float)")
    for n in range(1, depth+1):
        for a, name in enumerate(("H1","shift")):
            h = hist[a][n]
            assert sum(h.values()) == 3**n
            assert h[0] == a
            assert mins[a][n] == 1 if a else mins[a][n] > 1
            if n > 1:
                assert mins[a][n] >= mins[a][n-1]
                assert all(h[k] <= hist[a][n-1][k] for k in range(n))
            assert all(h[k] <= 3**k for k in h)
            M = sum(c*3**(n-k) for k,c in h.items())
            low = sum(c*3**(n-k) for k,c in h.items() if 2*k <= n)
            W = F(M,3**n)
            assert W == sum(F(c,3**k) for k,c in h.items())
            assert low >= a*3**n
            assert float(W)-1e-8 <= smooth[a][n] <= 3*float(W)+1e-8
            print(n, name, 3**n, mins[a][n], M, "%.9f" % float(W),
                  low, "%.9f" % (low/3**n), "%.9f" % smooth[a][n])
    print("PASS paired words across all depths:", sum(3**n for n in range(1,depth+1)))
    print("Exact integers are primary. Floating columns are diagnostics only.")


if __name__ == "__main__":
    main()

