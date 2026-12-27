"""Finite audit for Collatz L29--L30. Python >= 3.10, standard library.
Run python -B verify_L29_L30.py without -O.
The script cannot certify the interval theorem, the proof, or any cutoff.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import log, comb
from random import Random

A = F(16, 27)
D = (4, 6, 9)


def matches(w, k, h):
    out = {}
    for j in range(len(w) - k + 1):
        for i in range(j):
            if sum(x != y for x, y in zip(w[i:i+k], w[j:j+k])) <= h:
                out[j] = i
                break
    return out


def irredundant(starts, k):
    # Repeated deletion, independent of source choices.
    v = sorted(starts)
    j = 1
    while j + 1 < len(v):
        if v[j+1] <= v[j-1]+k:
            del v[j]
            j = max(j-1, 1)
        else:
            j += 1
    return v


def cut(w, k, h, t, force=False):
    """Use first occurrences in the raw part, even if sources overlap."""
    n = len(w)
    assert 1 <= t <= k <= n
    earlier = matches(w, k, h)
    cover = irredundant(earlier, k)
    marked = {p for j in earlier for p in range(j, j+k)}
    assert marked == {p for j in cover for p in range(j, j+k)}
    assert len(cover)*k <= 2*n
    assert all(z > x+k for x, z in zip(cover, cover[2:]))
    if earlier:
        assert n-len(marked) <= n-k+1-len(earlier)
        assert len(marked) >= len(earlier)+k-1
    spans, pos = [], 0
    for j in cover:
        dist = j-earlier[j]
        a = max(j, pos)
        for p in range(a, j+k):
            if w[p] != w[p-dist]:
                if a < p:
                    spans.append((a, p, dist))
                a = p+1
        if a < j+k:
            spans.append((a, j+k, dist))
        pos = j+k
    assert len(spans) <= len(cover)*(h+1)
    copies, painted = [], set()
    for lo, hi, d in spans:
        assert w[lo:hi] == w[lo-d:hi-d]
        # Keep t-1 positions on each side. Last copy can be shorter.
        left, right = lo+t-1, hi-t+1
        for j in range(left, right, t):
            m = min(t, right-j)
            i = next(i for i in range(j) if w[i:i+m] == w[j:j+m])
            copies.append((j, i, m))
            assert not painted.intersection(range(j, j+m))
            painted.update(range(j, j+m))
    assert painted <= marked
    assert len(marked)-len(painted) <= len(cover)*h+2*(t-1)*len(spans)
    assert len(copies) <= n//t + len(spans)
    boundary = {0, n}
    for j, i, m in copies:
        assert i+m <= j and not painted.intersection(range(i, i+m))
        boundary.update((i, i+m, j, j+m))
    edges = sorted(boundary)
    raw = []
    for l, r in zip(edges, edges[1:]):
        if l not in painted:
            assert not painted.intersection(range(l, r))
            raw.append((l, r))
    assert sum(r-l for l, r in raw) == n-len(painted)
    assert len(raw) <= 4*len(copies)+1
    # Each tuple (target, source, raw index) has shift target-source+raw_left.
    jobs = [(0, 0, s) for s in range(len(raw))]
    for j, i, m in copies:
        jobs += [(j, i, s) for s, (l, r) in enumerate(raw) if i <= l < r <= i+m]
    result = [None]*n
    for j, i, s in jobs:
        l, r = raw[s]
        v = j-i+l
        assert {j, i, l} <= boundary
        assert 0 <= v < v+(r-l) <= n
        assert all(x is None for x in result[v:v+r-l])
        result[v:v+r-l] = w[l:r]
    assert tuple(result) == w
    if force:
        b = [value(w[l:r]) for l, r in raw]
        assert sum(A**(j-i+raw[s][0])*b[s] for j, i, s in jobs) == value(w)
    return len(marked), len(painted), len(copies), len(raw), len(jobs)


def value(w):
    z = F(0)
    for d in reversed(w):
        z = (d+16*z)/27
    return z


def replay(w):
    q = 16**len(w)
    b = value(w)
    y = (-b.numerator * pow(b.denominator, -1, q)) % q or q
    v = y
    for d in w:
        v2 = (27*v+15)//16
        assert 16*v2-27*v == d
        v = v2
    assert y+b == A**len(w)*v
    return y


def row_basis(rows):
    # Pick actual rows and columns, and reconstruct each centered row.
    basis, cols, red, ops = [], [], [], []
    for idx, row in enumerate(rows):
        z = list(map(F, row))
        coeff = [F(0)]*len(rows)
        coeff[idx] = 1
        for col, normalized, op in zip(cols, red, ops):
            factor = z[col]
            z = [x-factor*y for x, y in zip(z, normalized)]
            coeff = [x-factor*y for x, y in zip(coeff, op)]
        if any(z):
            col = next(i for i, f in enumerate(z) if f)
            pivot = z[col]
            red.append([x/pivot for x in z])
            ops.append([x/pivot for x in coeff])
            basis.append(idx)
            cols.append(col)
    out = []
    for row in rows:
        z = list(map(F, row))
        coeff = [F(0)]*len(rows)
        for col, normalized, op in zip(cols, red, ops):
            factor = z[col]
            z = [x-factor*y for x, y in zip(z, normalized)]
            coeff = [x+factor*y for x, y in zip(coeff, op)]
        assert not any(z)
        assert all(sum(coeff[i]*rows[i][j] for i in basis) == row[j]
                   for j in range(len(row)))
        out.append([coeff[i] for i in basis])
    return basis, cols, out


def aligned(w, J):
    k = len(w)//J
    assert k*J == len(w)
    C = [w[j*k] for j in range(J)]
    rows = [tuple(w[j*k+t]-C[j] for t in range(k)) for j in range(J)]
    I, P, matrix = row_basis(rows)
    assert len(I) == len(P)
    assert all(abs(x.numerator) <= (15*J)**J and x.denominator <= (15*J)**J
               for row in matrix for x in row)
    B = [value(rows[i]) for i in I]
    z = A**k
    total = sum(z**j*(sum(x*b for x, b in zip(row, B))+C[j]*(1-z)/11)
                for j, row in enumerate(matrix))
    assert total == value(w)
    return len(I)


def audit_pivots():
    # Exhaustive binary matrices. Compare rank tests at each cutoff to
    # existence of a minor with sorted columns no later than the deadlines.
    count = 0
    for h, n in [(1, 3), (2, 4), (3, 4)]:
        for entries in product(range(2), repeat=h*n):
            mat = [entries[j*n:j*n+n] for j in range(h)]
            # Greedy independent columns via independent rows of transpose.
            chosen = row_basis(list(zip(*mat)))[0]
            if len(chosen) != h:
                continue
            for deadlines in combinations(range(n+h-1), h):
                deadlines = [d-i for i, d in enumerate(deadlines)]
                flag = all(len(row_basis([r[:deadlines[i]+1]
                                          for r in mat[:i+1]])[0]) == i+1
                           for i in range(h))
                if flag:
                    assert all(c <= t for c, t in zip(chosen, deadlines))
                    assert len(row_basis([tuple(row[c] for c in chosen)
                                          for row in mat])[0]) == h
                    count += 1
    return count


def audit_constants():
    # Exact enclosure of log 16, log 27 and of the normalized slack.
    def ln(x):
        t = F(x-1, x+1)
        low = sum(2*t**j/j for j in range(1, 142, 2))
        high = low + 2*t**143/(143*(1-t*t))
        return low, high
    l2, u2 = ln(2)
    l3, u3 = ln(3)
    assert 1-4*u2/(3*l3) > F("0.15876032857138")
    assert 1-4*l2/(3*u3) < F("0.15876032857140")
    assert (4*u2)/16 - 1 + (3*u3+8*u2)/1000 < -F(4, 5)
    assert 3*l3-4*u2 > F(1, 2) and 3*u3 < F(10, 3)
    # Test formal sparse monomial counts on small signed supports.
    for r in (1, 2, 3):
        starts = {v for v in product(range(-3, 4), repeat=r)
                  if sum(map(abs, v)) <= 3}
        layer = {(0,)*r}
        for m in range(1, 4):
            layer = {tuple(x+y for x, y in zip(u, v)) for u in layer for v in starts}
            assert len(layer) <= comb(3*m+2*r, 2*r)
    print("PASS rational enclosures, height slack and sparse monomials")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    audit_constants()
    total = ranks = cases = 0
    for n in range(1, 9):
        for w in product((4, 9), repeat=n):
            replay(w)
            total += 1
            for k in range(1, n+1):
                for h in range(min(k, 2)+1):
                    for t in sorted({1, min(2, k), max(1, k//3), k}):
                        cut(w, k, h, t, force=(t==1 and h==0))
                        cases += 1
                if n % k == 0:
                    aligned(w, k)
                    ranks += 1
    rng = Random(122129)
    for rep in range(200):
        k = rng.randrange(2, 15)
        J = rng.randrange(3, 11)
        templates = [tuple(rng.choices(D, k=k)) for _ in range(1+rep % J)]
        w = sum(rng.choices(templates, k=J), ())
        aligned(w, J)
        ranks += 1
        replay(w)
        total += 1
        for h in [0, 1, 2]:
            cut(w, k, h, max(1, k//4), True)
            cases += 1
    for w in [(4,)*120, (4, 6, 9)*40, (4, 4, 6, 9)*30,
              tuple(rng.choices((0, 1, 2, 15), k=120))]:
        for j in (4, 6, 10, 12):
            aligned(w, j)
            ranks += 1
        for t in (1, 3, 8, 15):
            cut(w, 30, 1, t, True)
            cases += 1
    print("PASS coverage, raw sources and exact reconstruction:", cases)
    print("PASS seed replays:", total, "aligned rank identities:", ranks)
    print("PASS ordered pivot witnesses:", audit_pivots())
    # Several overlapping sources, all raw. The mismatch is left uncovered.
    original = list(rng.choices(D, k=100))
    w = original + original[10:75] + original[15:80] + original[25:90]
    w[201] = 4 if w[201] != 4 else 9
    w = tuple(w)
    print("Example N=295 k=60 h=1 t=3 (U, kept copies in digits, jobs of copying,"
          " raw intervals, expanded terms):", cut(w, 60, 1, 3, True))
    print("PASS finite checks only")


if __name__ == "__main__":
    main()

