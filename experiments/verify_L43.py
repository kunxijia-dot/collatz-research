"""L43. Python 3.10+, standard library. Run python -B verify_L43.py."""
from bisect import bisect_left, bisect_right
from fractions import Fraction as F
from itertools import product, permutations
from collections import Counter

assert __debug__, "Run without -O"
D = (4, 6, 9)
lam = F(27, 16)


def offset(w, base=0):
    a = 0
    for i, d in enumerate(w):
        a = 27*a + (d-base)*16**i
    return a


def seed(w):
    m = 16**len(w)
    return -offset(w)*pow(27, -len(w), m) % m


def orbit(y, n):
    assert isinstance(y, int) and y > 0
    ds, ys = [], [y]
    for _ in range(n):
        z = (27*y+15)//16
        ds.append(16*z-27*y)
        ys.append(z)
        y = z
    return tuple(ds), ys


def basic():
    diff = [d-e for d in D for e in D if d != e]
    assert len({v % 16 for v in diff+[0]}) == 7
    assert all(not (x+a in D and x+b in D and x+a+b in D)
               for x in D for a in diff for b in diff)
    for m in range(1, 6):
        for h in range(1, 5*m//11+1):
            assert not any((27*h+m*v) % 16 == 0 and
                           11*abs(27*h+m*v) <= 16*5*m for v in diff+[0])
    assert {u for u in range(16) if (27*u+4) % 16 == 0} == {4}


def brute(b, f, m):
    # w is listed in increasing shift order, NOT chronological order.
    for c in D:
        for w in product(D, repeat=m):
            if c in (w[0], w[-1]):
                continue
            if (b*sum(i-c for i in w)-c*(f-b)) % 11:
                continue
            a = F(offset(w[::-1], c), (f-b)*16**(m-1))
            if a > 0:
                yield a, c, w


def check_short():
    r = [x for m in (1, 2) for x in brute(8, 7, m)]
    assert r == [(F(161, 16), 9, (4, 6)), (F(183, 16), 9, (6, 4))]
    print("L34", r)
    for b, f in permutations(D, 2):
        records = [x for m in range(1, 5) for x in brute(b, f, m)]
        print("b,f", b, f, "counts m=1..4",
              [sum(len(w) == m for _, _, w in records) for m in range(1, 5)])
        j = int(abs(f-b) == 3)
        for m in range(2, 10):
            ok = [(t*lam**j, c, w) for t,c,w in brute(b,f,m)
                  if t*lam**j < 1 and t.denominator % 5]
            if ok:
                a, c, w = min(ok)
                print("first direct nontrivial shrink with lag", j, m, a, c, w)
                # Independent finite prefix with two markers.
                ds = tuple(f if i in (m, 2*m+1) else b for i in range(4*m+3))
                y = seed(ds)
                inp, ys = orbit(y, len(ds))
                assert inp == ds
                num = sum((v-c)*(11*ys[i+j]+b) for i,v in enumerate(w))-c*(f-b)
                z, rem = divmod(num, 11*(f-b))
                assert rem == 0 and 0 < z < y
                out, _ = orbit(z, len(ds)-m-j+1)
                assert out == tuple(c+sum((v-c)*(ds[n+i+j] == f)
                                          for i,v in enumerate(w)) for n in range(len(out)))
                break
        else:
            raise AssertionError((b,f))


def chunks(c, lo, hi, m):
    coeff = [16**(m-1-i)*27**i for i in range(lo, hi)]
    choices = [tuple(x-c for x in D if x != c or i not in (0, m-1))
               for i in range(lo, hi)]
    for v in product(*choices):
        yield sum(x*y for x,y in zip(v,coeff)), v


def count(m, c, mod5):
    # Split the integer numerator. Keep the actual short half to recover
    # shrinking responses. All comparisons and residue tests are exact.
    B = 16**(m-1)
    k = m//2
    M = 55 if mod5 else 11
    target, = [r for r in range(M) if (4*r-5*c*B) % 11 == 0 and (not mod5 or r % 5 == 0)]
    left = [[] for _ in range(M)]
    words = {}
    for x,v in chunks(c, 0, k, m):
        assert x not in words
        words[x] = v
        left[x % M].append(x)
    for r in left:
        r.sort()
    n, small = 0, []
    for a,w in chunks(c, k, m, m):
        r = left[(target-a) % M]
        l = bisect_right(r, -a)
        n += len(r)-l
        for x in r[l:bisect_left(r, 5*B-a)]:
            v = tuple(i+c for i in words[x]+w)
            assert x+a == offset(v[::-1], c)
            small.append((F(x+a, 5*B), c, v))
    return n, small


def all_counts(mod5):
    total = 0
    smaller = []
    for m in range(1, 22):
        for c in D:
            n, small = count(m, c, mod5)
            if m <= 9:
                direct = [x for x in brute(4,9,m) if x[1] == c and
                          (not mod5 or x[0].denominator % 5)]
                assert len(direct) == n and sorted(small) == sorted(x for x in direct if x[0] < 1)
            total += n
            smaller.extend(small)
    smaller.sort()
    assert len(set(x[0] for x in smaller)) == len(smaller)
    print("mod5 required", mod5, "all, smaller", total, len(smaller), "min", smaller[0])
    print("smaller by width", sorted(Counter(len(w) for _,_,w in smaller).items()))
    assert (total,len(smaller)) == ((201942096,2187) if mod5 else (1009878766,10720))
    return smaller


def chains(small):
    g = 21
    a, c, w = small[0]
    assert (a, c, w) == (F(18576064945299, 2**55), 6, tuple(map(int,"949444494699494")))
    assert a*lam**14 < 1 < a*lam**15
    assert len([t for t,c,w in small if len(w)<=15]) == 79
    # Each Q represents a new layer. The maps use only the current state,
    # the current Q and the next Q. Test every layer's output by F itself.
    layers = [(16**20, 4, (4,)*20+(9,))]
    for t,c,w in reversed(small):
        assert c == 6
        block = (c,)*(g-len(w))+w[::-1]
        Q = t*16**20
        assert Q.denominator == 1 and 5*Q == offset(block,c)
        assert (4*Q-c*16**20) % 11 == 0
        layers.append((int(Q), c, block))
    assert all(x[0] > y[0] for x,y in zip(layers,layers[1:]))
    old = [tuple(map(int,"6"*17+"4994")),tuple(map(int,"494996646466469994644"))]
    print("old L42 layer indices", [next(i for i,x in enumerate(layers) if x[2]==w) for w in old])
    for w in [old[-1], small[0][2][::-1]]:
        assert offset(w,6) % 4 == 2
    for order in ("1011","01001","11010"):
        def expand(b, block):
            return sum((block if i=="1" else (b,) for i in order), ())
        ds = expand(4,layers[0][2])
        y = seed(ds+(4,)*20)
        start = y
        Q,b = layers[0][:2]
        points = [0]
        for i in order:
            points.append(points[-1]+(21 if i=="1" else 1))
        orig, Y = orbit(y,len(ds))
        assert orig == ds
        for R,c,block in layers[1:]:
            T, rem = divmod(11*y+b,Q)
            assert not rem
            z, rem = divmod(R*T-c,11)
            assert not rem and 0<z<y
            out,Z = orbit(z,len(ds))
            assert out == expand(c,block)
            for i in points:
                assert (11*Z[i]+c)*Q == (11*Y[i]+b)*R
                assert (11*Z[i]+c) % R == 0
            Q,b,y,Y = R,c,z,Z
        print("order",order,"steps",len(ds),"descents",len(layers)-1,
              "start",start,"end",y)
    # Sharp lag test with an arbitrary initial prefix and no alignment assumption.
    ds = (9,6,4,9,6,6,4)*2 + (4,9)+(4,)*14+(9,)+(4,)*15+(9,)+(4,)*20
    y = seed(ds)
    d,Y = orbit(y,len(ds))
    assert d==ds
    w = small[0][2]
    z,rem = divmod(sum((v-6)*(11*Y[14+i]+4) for i,v in enumerate(w))-30,55)
    assert not rem and 0<z<y
    out,_ = orbit(z,len(ds)-28)
    assert out == tuple(6+sum((v-6)*(ds[n+14+i]==9) for i,v in enumerate(w))
                        for n in range(len(out)))
    print("lag 14 output steps", len(out))


if __name__ == "__main__":
    basic()
    check_short()
    regular = all_counts(True)
    special = all_counts(False)
    assert set(regular) <= set(special)
    chains(regular)
    print("All finite checks passed.")
