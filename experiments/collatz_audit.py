"""Exact, dependency-free audit. Python 3.10+. No floating-point decisions.

Run: python collatz_audit.py --blocks 16 --scan 1000000
Outputs are written beside this script. Finite checks are not infinite proofs.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import argparse, csv, json, platform, shutil, time

BLOCKS = {'P': (1, 1, 2), 'Q': (1, 2, 1), 'R': (2, 1, 1)}
BS = {'P': 19, 'Q': 23, 'R': 29}
RS = {'P': 7, 'Q': 27, 'R': 9}

def v2(n):
    if n == 0:
        raise ValueError('v2(0) is infinite')
    return (abs(n) & -abs(n)).bit_length()-1

def step(n):
    a = v2(3*n+1)
    return (3*n+1)//(1 << a), a

def trace(n, k):
    states, heights = [n], []
    for _ in range(k):
        n, a = step(n)
        states.append(n); heights.append(a)
    return states, tuple(heights)

def affine(word):
    # after k steps: (3**k * n + B) / 2**A
    A = B = 0
    for a in word:
        B = 3*B + (1 << A)
        A += a
    return 3**len(word), B, 1 << A

def cylinder(word):
    M, B, D = affine(word)
    mod = 2*D
    r = ((D-B)*pow(M, -1, mod)) % mod
    assert r % 2 == 1
    assert trace(r, len(word))[1] == tuple(word)
    return r, mod

def block_composition(word):
    C = 0
    for i, letter in enumerate(word):
        C = 27*C + 16**i*BS[letter]
    return C

def screen_depths(maxdepth, bound):
    # Each node stores its least positive residue and the state reached from it.
    # Every child is lifted by its unique t in 0..15. Streaming DFS uses O(depth).
    minima = [None]*(maxdepth+1)
    minwords = ['']*(maxdepth+1)
    counts = [0]*(maxdepth+1)
    smallcounts = [0]*(maxdepth+1)
    def visit(j, r, x, mod, M, word):
        counts[j] += 1
        if minima[j] is None or r < minima[j]:
            minima[j], minwords[j] = r, word
        if r <= bound:
            smallcounts[j] += (bound-r)//mod+1
        if j == maxdepth:
            return
        inv = pow(M, -1, 16)
        for letter in BLOCKS:
            t = (((RS[letter]-x)//2)*inv) % 16
            r1 = r+mod*t
            y = x+2*M*t
            assert y % 32 == RS[letter]
            x1 = (27*y+BS[letter])//16
            assert x1 % 2 == 1
            visit(j+1, r1, x1, mod*16, M*27, word+letter)
    visit(0, 1, 1, 2, 1, '')
    rows=[]
    for j in range(maxdepth+1):
        assert counts[j] == 3**j
        r = minima[j]
        if j:
            _, a = trace(r, 3*j)
            assert a == sum((BLOCKS[c] for c in minwords[j]), ())
        rows.append(dict(blocks=j, steps=3*j, modulus=2*16**j,
                         residue_classes=counts[j],
                         density_among_odds=str(F(3,16)**j),
                         minimum=r, minimum_word=minwords[j],
                         survivors_at_most_bound=smallcounts[j]))
    return rows

def finite_checks():
    basic={}
    for name, w in BLOCKS.items():
        assert affine(w)==(27,BS[name],16)
        assert cylinder(w)==(RS[name],32)
        basic[name]={'word':w,'b':BS[name],'residue':RS[name],
                     'trace':trace(RS[name],3)[0]}
        # Rational-base tree: m=(x+1)/2, 16*m_next=27*m+d.
        d=(BS[name]-11)//2
        assert d in (4,6,9)
        m=(RS[name]+1)//2
        assert (27*m+d)%16==0
    # Independent exhaustive check, including 64 different lifts of each class.
    for n in range(1,2048,2):
        a=trace(n,3)[1]
        for name,w in BLOCKS.items():
            assert (a==w) == (n%32==RS[name])
    pairs={str(w):cylinder(w) for w in product((1,2),repeat=2)}
    assert cylinder((1,2))==(11,16)
    assert cylinder((2,1))==(9,16)
    independent_minima=[]
    for j in range(1,8):
        candidates=[]
        for word in product('PQR',repeat=j):
            C=block_composition(word)
            mod=2*16**j
            r=((16**j-C)*pow(27**j,-1,mod))%mod
            # A separate closed-form residue calculation, checked by exact valuations.
            assert trace(r,3*j)[1]==sum((BLOCKS[c] for c in word),())
            candidates.append(r)
        assert len(set(candidates))==3**j
        independent_minima.append(min(candidates))
    assert independent_minima==[7,41,91,2215,3227,36489,36489]
    # Uniform determination mod 64 holds only if A+1 <= 6.
    mod64={name:[r for r in range(1,64,2) if r%32==RS[name]] for name in BLOCKS}
    two_blocks={a+b:cylinder(BLOCKS[a]+BLOCKS[b]) for a in BLOCKS for b in BLOCKS}
    assert len({r for r,m in two_blocks.values()})==9
    restricted_first=[r for r in range(1,64,2) if step(r)[1] in (1,2)]
    restricted_two=[r for r in range(1,64,2) if all(a in (1,2) for a in trace(r,2)[1])]
    assert len(restricted_first)==24 and len(restricted_two)==18
    # Same residue mod 64, different two-block survival.
    witness=None
    for n in range(1,512,2):
        other=n+64
        def survives(x):
            a=trace(x,6)[1]
            return a[:3] in BLOCKS.values() and a[3:] in BLOCKS.values()
        if survives(n)!=survives(other):
            witness={'n':n,'n_plus_64':other,'first':trace(n,6)[1],
                     'second':trace(other,6)[1]}
            break
    assert witness is not None
    # (2,2,2) needs mod 128, so mod 64 cannot determine even this triple.
    triple_222={'1':trace(1,3)[1],'65':trace(65,3)[1]}
    assert triple_222['1'] != triple_222['65']
    # Periodic shadows, residues, and exact repetition obstruction.
    repeat_cases=0
    for p in range(1,6):
        for word in product('PQR', repeat=p):
            C=block_composition(word); D=27**p-16**p
            r=F(-C,D)
            assert F(-29,11)<=r<=F(-19,11)
            for N in range(1,2*p+2):
                prefix=(word*((N+p-1)//p))[:N]
                aw=sum((BLOCKS[c] for c in prefix),())
                n,mod=cylinder(aw)
                z=D*n+C
                assert z%mod==0 and mod<=z
                assert z < F(27**p)*(n+F(29,11))
                repeat_cases += 1
    # Periodic shadow with a nonempty preperiod U.
    preperiod_cases=0
    for h in range(1,4):
        for U in product('PQR',repeat=h):
            CU=block_composition(U)
            for p in range(1,4):
                for W in product('PQR',repeat=p):
                    CW=block_composition(W); DW=27**p-16**p
                    d=27**h*DW; E=16**h*CW+DW*CU
                    shadow=F(-E,d)
                    assert F(-29,11)<=shadow<=F(-19,11)
                    N=h+2*p
                    aw=sum((BLOCKS[c] for c in U+W+W),())
                    n,mod=cylinder(aw)
                    assert (d*n+E)%mod==0
                    assert mod<=d*n+E<F(27**(h+p))*(n+F(29,11))
                    preperiod_cases+=1
    # Lifted odd endpoint alone is insufficient for arbitrary height scripts.
    # Here endpoint + inner parity happen to be equivalent for the three blocks.
    # Check compression identity and exact q/p formulas on actual positive orbits.
    compression_cases=0
    coefficient_counterexample=None
    for n0 in range(1,10000,2):
        n=n0; A=B=0
        for k in range(1,21):
            old=n; n,a=step(n)
            B=3*B+(1<<A); A+=a
            anext=v2(3*n+1); t=(anext-1)//2
            four=4**t
            compressed=(3*n+1-four)//(3*four)
            assert compressed>0 and compressed%2==1
            assert step(n)[0]==step(compressed)[0]
            p=F(3**k,1<<(A+2*t))
            q=F(B,1<<(A+2*t))-F(four-1,3*four)
            ratio=F(B,3**k)-F((1<<A)*(four-1),3**(k+1))
            assert q/p==ratio and p*n0+q==compressed
            if n0>1 and p<1 and compressed>=n0 and coefficient_counterexample is None:
                coefficient_counterexample=dict(n0=n0,k=k,state=n,compressed=compressed,
                                               p=str(p),q=str(q),ratio=str(ratio))
            compression_cases+=1
    return dict(blocks=basic,pair_cylinders=pairs,mod64_blocks=mod64,
                two_block_cylinders=two_blocks,mod64_first_restricted=restricted_first,
                mod64_two_restricted=restricted_two,mod64_witness=witness,
                mod64_222=triple_222,repeat_cases=repeat_cases,
                preperiod_cases=preperiod_cases,
                independent_closed_form_minima=independent_minima,
                compression_cases=compression_cases,
                coefficient_counterexample=coefficient_counterexample)

def direct_scan(bound,maxdepth):
    counts=[0]*(maxdepth+1)
    for n0 in range(1,bound+1,2):
        counts[0]+=1
        n=n0
        for j in range(1,maxdepth+1):
            a=[]
            for _ in range(3):
                n,h=step(n)
                a.append(h)
            if tuple(a) not in BLOCKS.values():
                break
            counts[j]+=1
    return counts

def mahler_bounded_search(bound=1000, max_index=80):
    # Closed intervals; every endpoint is an exact rational.
    lo,hi=F(4,11),F(9,11)
    intervals=[(F(m)+lo,min(F(m)+hi,F(bound)))
               for m in range(bound+1) if F(m)+lo<=bound]
    history=[{'last_index':0,'intervals':len(intervals)}]
    power=F(1)
    for j in range(1,max_index+1):
        power*=F(27,16)
        refined=[]
        for a,b in intervals:
            # ceil(power*a-hi), floor(power*b-lo)
            u,v=power*a-hi,power*b-lo
            first=-((-u.numerator)//u.denominator)
            last=v.numerator//v.denominator
            for m in range(first,last+1):
                left=max(a,(m+lo)/power)
                right=min(b,(m+hi)/power)
                if left<=right:
                    refined.append((left,right))
        intervals=refined
        history.append({'last_index':j,'intervals':len(intervals)})
        if not intervals:
            break
    return {'theta_upper_bound':bound,'max_index':max_index,
            'empty':not intervals,'history':history,
            'surviving_intervals':[[str(a),str(b)] for a,b in intervals[:10]]}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--blocks',type=int,default=16)
    ap.add_argument('--scan',type=int,default=1000000)
    args=ap.parse_args()
    start=time.perf_counter()
    checks=finite_checks()
    mahler=mahler_bounded_search()
    rows=screen_depths(args.blocks,args.scan)
    direct=direct_scan(args.scan,args.blocks)
    assert direct==[r['survivors_at_most_bound'] for r in rows]
    result={'python':platform.python_version(),'lean':shutil.which('lean'),
            'lake':shutil.which('lake'),'parameters':vars(args),
            'checks':checks,'levels':rows,'direct_scan_counts':direct,
            'mahler_bounded_search':mahler,
            'elapsed_seconds':round(time.perf_counter()-start,3),
            'scope':'Finite exact checks; theorems are proved in the accompanying report.'}
    out=Path(__file__).resolve().parent
    (out/'audit_results.json').write_text(json.dumps(result,ensure_ascii=False,indent=2),encoding='utf-8')
    with (out/'survival_levels.csv').open('w',newline='',encoding='utf-8-sig') as f:
        wr=csv.DictWriter(f,fieldnames=rows[0]); wr.writeheader(); wr.writerows(rows)
    print(json.dumps(result,ensure_ascii=False,indent=2))

if __name__=='__main__':
    main()
