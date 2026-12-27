"""Exact finite checks for the L40 proof. Python 3.10+, standard library only."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd
from fractions import Fraction

D = (4, 6, 9)
diff = [(b - a) % 16 for a in D for b in D]
assert __debug__, "Run with assertions enabled"
assert sorted(diff) == [0, 0, 0, 2, 3, 5, 11, 13, 14]
weights = {0: 2, **{i: 1 for i in diff if i}}

def edges(u, h):
    return [(a, b) for a in D for b in D if (27*h + b - u*a) % 16 == 0]

def weight7(u, h):
    return {0: 0, 1: 1, 3: 2}[len(edges(u, h))]

def local_check():
    full = [(u, h) for u in range(1,16) for h in range(16) if len(edges(u, h)) == 3]
    assert full == [(1, 0), (7, 2)]
    print("full nodes (u,h) mod 16", full)
    profile = Counter()
    for u in range(7, 256, 16):
        for h in range(256):
            E = edges(u, h)
            children = [(27*h + b - u*a)//16 for a,b in E]
            assert sum(weight7(u, v) for v in children) <= 2*weight7(u,h)
            if len(E) == 3:
                profile[tuple(sorted(len(edges(u,v)) for v in children))] += 1
    assert sum(profile.values()) == 256
    print("mod 256 case u = 7, all 4096 nodes, full-node child degrees", sorted(profile.items()))
    scores = [sum(weights.get((c + v*d) % 16, 0) for d in D)
              for c in range(16) for v in range(1,16)]
    assert len(scores) == 240 and max(scores) == 4
    print("delayed cases", len(scores), "max sum", max(scores))

def val16(x):
    assert x
    n = 0
    while x % 16 == 0:
        n += 1
        x //= 16
    return n

def lag(a, b):
    assert b % 2 == 1 and a % 16 and a != b
    if a % 16 == b % 16:
        return val16(a-b)
    return int((a - 7*b) % 16 == 0)

def cap(n, L):
    j = min(n,L)
    return 3**j * 2**(n-j)

def nodes(a,b,h,n):
    # b z = a y + h. No reduction of h modulo a large integer is needed.
    @lru_cache(None)
    def count(t,m):
        if m == 0:
            return 1
        ans = 0
        for d,e in product(D,repeat=2):
            s = 27*t + b*e - a*d
            if s % 16 == 0:
                ans += count(s//16,m-1)
        return ans
    return count(h,n)

def residues(n):
    # Compute the source residues by concatenating inverse branches.
    S = {0}
    for j in range(1,n+1):
        M = 16**j
        inv = pow(27,-1,M)
        S = {((16*r-d)*inv) % M for r in S for d in D}
        assert len(S) == 3**j
    return S

def valid(y,n):
    for j in range(n):
        z = (27*y+15)//16
        if 16*z-27*y not in D:
            return False
        y = z
    return True

def compare():
    n = 7
    M = 16**n
    R = residues(n)
    assert all(valid(y,n) for y in R)
    stats = Counter()
    for a in range(1,184):
        for b in range(a+1,184):
            if gcd(a,b)>1 or (b-a)%11:
                continue
            A,B = (a,b) if b%2 else (b,a)
            H = 9*(A-B)//11
            mult = pow(B,-1,M)
            cnt = sum(((A*y+H)*mult) % M in R for y in R)
            assert cnt == nodes(A,B,H,n)
            k = val16(A)
            U = (A//(16**k))*27**k
            t = 9*(U-B)//11
            assert cnt == 3**k * nodes(U,B,t,n-k)
            if U == B:
                assert (a,b)==(16,27) and cnt==3**n
            else:
                L = lag(U,B)
                assert cnt <= 3**k * cap(n-k,L)
            stats[cnt] += 1
    assert sum(stats.values()) == 854
    print("ratio pairs, n=7, direct residue counts versus recursion", sorted(stats.items()))
    # At the last edge a path may enter a dead state. Count these separately.
    graph = {}
    todo = [-18]
    while todo:
        h = todo.pop()
        if h in graph:
            continue
        assert len(graph) < 5
        graph[h] = [(27*h+183*e-161*d)//16 for d,e in product(D,repeat=2)
                    if (27*h+183*e-161*d)%16 == 0]
        todo.extend(graph[h])
    assert graph == {-18:[-2,-45,-18], -2:[25,-18,9], -45:[], 9:[],25:[]}
    live = {s for s in graph if graph[s]}
    tally = Counter({-18:1})
    f,g = 1,2
    for n in range(1,24):
        next_counts = Counter()
        for s,count in tally.items():
            for child in graph[s]:
                next_counts[child] += count
        tally = next_counts
        assert nodes(161,183,-18,n) == 3*f
        assert sum(tally.values()) == 3*f and sum(tally[s] for s in live) == g
        if n==7:
            print("depth 7 all vs extendible",3*f,g)
        f,g = g,f+g
    print("161/183: all finite paths = 3 F_(n+1), n=1..23 pass")

def slope_checks():
    n = 8
    M = 16**n
    R = residues(n)
    tests = 0
    for a,b in [(7,1),(87,1),(103,1),(161,183),(2,1),(3,5),(1,3),(-1,1)] + [
            (1+16**j*v,1) for j in range(1,6) for v in (1,2,4,8,11)]:
        for h in (0,2,-1,5,130,210,9*(a-b)*pow(11,-1,M)%M):
            linear = nodes(a,b,h,n)
            L = lag(a,b)
            inv = pow(b,-1,M)
            assert linear <= cap(n,L)
            assert linear == sum(((a*y+h)*inv) % M in R for y in R)
            # Nonlinear perturbation. All secant slopes agree mod 16^(L+1).
            c = 16**(L+1)
            nonlinear = sum(((a*y+h+c*y*y)*inv) % M in R for y in R)
            assert nonlinear <= cap(n,L)
            tests += 1
    print("linear and quadratic residue checks at depth 8",tests,"pairs")

def constants():
    # Verify a rational majorant for the sum over heights, cf. section 4.
    assert Fraction(1) + Fraction(1,14) + 1 < 3
    assert 2*2*3 / (1-Fraction(3,32)) < 14
    assert 27 < 16**2
    assert 14*183**2*Fraction(2,3)**100 < Fraction(12,10**13)

def dense_exceptions():
    x0,z0 = Fraction(-828,1417),Fraction(-19524,42355)
    for seed,block in [(x0,(4,9,9)),(z0,(4,6,6,6))]:
        x = seed
        for d in block:
            assert x.denominator%2 and (27*x.numerator + d*x.denominator)%16 == 0
            x = (27*x+d)/16
        assert x==seed and gcd(seed.denominator,22)==1
    def input_residue(x,mod):
        return x.numerator*pow(x.denominator,-1,mod)%mod
    total=0
    for n in range(7):
        for word in product(D,repeat=n):
            x = x0
            for d in reversed(word):
                x = (16*x-d)/27
            slope = (11*z0+9)/(11*x+9)
            a,b = slope.numerator,slope.denominator
            assert a>0 and b>0 and a%11 == b%11 != 0
            r = slope
            if r<1:
                r = 1/r
            while r>1:
                r = r*16/27
            assert r!=1
            m = n+8
            M = 16**m
            t0 = input_residue((11*x+9)/b,M)
            t = t0 + M*((9*pow(b,-1,11)-t0)*pow(M,-1,11)%11+11)
            y1,ry = divmod(b*t-9,11)
            z1,rz = divmod(a*t-9,11)
            assert not ry and not rz and y1>0 and z1>0
            assert y1%M == input_residue(x,M) and z1%M == input_residue(z0,M)
            assert valid(y1,m) and valid(z1,m)
            total+=1
    print("periodic tails and positive CRT representatives",total)

if __name__ == "__main__":
    local_check()
    compare()
    slope_checks()
    constants()
    dense_exceptions()
    print("L40 finite checks passed.")
