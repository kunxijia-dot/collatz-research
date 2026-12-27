"""L36: simultaneous equalities in the L34 binary branch, Python >=3.10.
Run without flags to verify, or add --export to write L36_certificate.json
in this directory (refuses to overwrite). No external packages needed.
"""
import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

STARTS = (
    1284557936532994956953466670966361158878487293817699701635,
    2110831866612831772262756314698988420700154193602552201216,
    3485917616613875411635631022549693750845880246736466787971,
    5266683654110399826254944235281179766427925330534139431824,
)
D = 52
M = 16**D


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


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def sign_count(S, d, h, limit=26):
    """Count all signed filters for a fixed h by stripping lowest coefficients.
    Keys are (remaining numerator, running total, running state sum).
    Distinct coefficient vectors are counted, not all ways to realize a pair.
    """
    data = {(11*h, 0, 0): 1}
    for i in range(d):
        out = defaultdict(int)
        p = 16**(d-i)
        inv = pow(p, -1, 27)
        for (r, a, b), count in data.items():
            low = (r*inv+limit) % 27-limit
            for c in range(low, limit+1, 27):
                out[((r-c*p)//27, a+c, b+c*S[i])] += count
        data = out
    return sum(v for (c, a, b), v in data.items()
               if abs(c) <= limit and a+c == 0 and b+c*S[d] == 0)


def all_h_bound(s, d):
    # 13*(d+1)*B*16^d / [11*(s-B)], B=27/43.
    return (13*(d+1)*27*16**d) // (11*(43*s-27))


def shortest_checks():
    expected = [[2236220465, 0, 0, 0, 0, 0], [1178, 0, 0, 0], [0, 0], [0]]
    for i, t in enumerate(STARTS):
        S, _ = trajectory(t)
        assert all_h_bound(S[0], 47) == 0
        counts = [sign_count(S, 48, h) for h in range(1, all_h_bound(S[0],48)+1)]
        assert counts == expected[i]
        if not any(counts):
            n1 = sign_count(S,49,1)
            assert n1 == (1210730559958 if i == 2 else 732864988125)
        print("start", i+1, "| L=49 counts:", counts,
              "| first L:", 49 if any(counts) else 50)
    # Literal cross-check for a smaller coefficient box.
    for S in ([3,5,8,13], [7,9,13,15], [1,3,5,7], [5,5,8,9]):
        C = Counter()
        for c in product(range(-4,5), repeat=4):
            if not sum(c) and not dot(c,S):
                H = sum(v*27**i*16**(3-i) for i,v in enumerate(c))
                assert H % 11 == 0
                C[H//11] += 1
        assert all(sign_count(S,3,h,4)==v for h,v in C.items())


def centered(S, E):
    """All solutions with w=13+c in [0,26]^53 at the central record."""
    k = sum(E[:D])
    assert 16*S[0] > 11*k
    bound = (13*k*M)//(11*S[0])
    assert k == 18 and bound == 252316
    divisors = [16**i for i in range(D,0,-1)]
    table = [[((j*pow(p,-1,27)+13)%27)-13 for j in range(27)] for p in divisors]
    rows = {}
    for h in range(bound+1):
        v = 11*h
        c = []
        for p, tab in zip(divisors,table):
            x = tab[v%27]
            v = (v-x*p)//27
            c.append(x)
        if abs(v)>13 or v+sum(c)!=0:
            continue
        c.append(v)
        if dot(c,S):
            continue
        rows[h]=c
        if h:
            rows[-h]=[-x for x in c]
    assert len(rows)==941 and max(rows)==33185
    for h,c in rows.items():
        assert len(c)==53 and min(c)>=-13 and max(c)<=13
        assert sum(c)==0 and dot(c,S)==0
        assert sum(v*27**i*16**(D-i) for i,v in enumerate(c))==11*h
    assert dot([13]*53,S) == 725618806776252186357587580502339120391394329573446116457523863500030186
    return rows


def bits_rank(mask_rows):
    """Exact elimination over F_2 using Python integer bitsets."""
    basis={}
    for v in mask_rows:
        while v:
            b=v.bit_length()-1
            if b not in basis:
                basis[b]=v
                break
            v ^= basis[b]
    return len(basis)


def rank_certificate(rows):
    # Check the scaled coordinates c_2,...,c_51, H(c)/2^v.
    certificate=[]
    for v in range(5):
        q=2**v
        group=sorted(h for h in rows if (h-1)%q==0)
        base=group[0]
        masks=[]
        for h in group[1:]:
            c=[x-y for x,y in zip(rows[h],rows[base])]
            mask=sum((c[i]%2)<<(i-2) for i in range(2,D))
            mask |= ((11*(h-base)//q)%2) << (D-2)
            masks.append(mask)
        rank=bits_rank(masks)
        assert rank==51
        assert gcd(*(h-base for h in group))% (2*q)==q
        certificate.append((v,len(group),rank))
    assert [a[1] for a in certificate]==[941,498,249,131,72]
    print("lost bits, size, scaled rank:",certificate)
    return certificate


def trace_checks(rows,S,E):
    traces={h:tuple(dot(c,E[j:j+D+1]) for j in range(4)) for h,c in rows.items()}
    sizes=[]
    for r in range(5):
        z=Counter(v[:r] for v in traces.values())
        sizes.append((len(z),max(z.values()),sum(x*(x-1)//2 for x in z.values())))
    assert sizes==[(1,941,442270),(13,253,76518),(67,91,15443),
                   (249,33,3578),(545,19,855)]
    print("trace classes, largest, tied pairs:",sizes)
    assert traces[8]==(0,0,0,16) and traces[15]==(-16,27,0,0)
    counts=Counter()
    for u,v in combinations(rows,2):
        for a,b in zip(traces[u],traces[v]):
            if a!=b:
                assert (a-b)%16==0
                break
        else:
            counts[gcd(u-v,16)] += 1
    assert counts=={1:384,2:241,4:94,8:66,16:70}
    group=[h for h in rows if (h-1)%16==0]
    assert Counter(rows[h][-1]+13 for h in group)=={8:50,24:22}
    assert len(set(traces[h] for h in group))==67
    assert len(set(h%32 for h in group))==2
    # Recompute shifted sums and candidate divisibility from original states.
    assert S[56]%16==12 and E[55]==0
    for h,c in rows.items():
        for j in range(4):
            assert 16*dot(c,S[j+1:])==27*dot(c,S[j:])-11*traces[h][j]
    for e in (0,1):
        numerator=27*S[56]-11*e
        residue={h:(16*dot(c[:-1],S[5:57])+c[-1]*numerator)%16
                 for h,c in rows.items()}
        assert numerator%16 == (4 if not e else 9)
        assert len(set(residue[h] for h in group))==1
        assert len(set(residue.values()))==(4 if not e else 16)
        failing=sum(v for g,v in counts.items() if g*numerator%16)
        assert failing==(625 if not e else 785)
        print("trial bit",e,"| 72 subfamily all pass | failing among 855:",failing)
    return traces, sizes

# A found witness. Its search is not needed to reproduce the proof.
# The coefficients pair with group72 in INCREASING order of h.
LIFT = [
    -4, 0, -3, 1, -6, -6, 5, 4, -1, -3, -1, -3, -1, 7, 7, 6,
    5, -5, 7, -1, 3, 6, 4, -7, -3, 3, -6, -1, -2, -1, 1, 7,
    -8, -4, 3, -4, -7, 5, 7, -4, 2, 8, 2, 1, -7, 0, -7, 0,
    6, -1, -5, 1, 4, 1, 2, 1, 1, -2, -2, -3, 3, -2, 1, 0,
    3, -3, 0, -3, -3, 3, 2, -3
]


def recover(rows, S, E):
    group=sorted(k for k in rows if k%16==1)
    assert len(group)==len(LIFT)==72 and sum(LIFT)==0
    raw=[dot(LIFT,[13+rows[k][i] for k in group]) for i in range(D+1)]
    assert all(x%16==0 for x in raw)
    c=[x//16 for x in raw]
    assert sum(c)==0 and max(map(abs,c))==26 and sum(max(0,x) for x in c)==289
    H=sum(x*27**i*16**(D-i) for i,x in enumerate(c))
    assert H==-763*11 and dot(LIFT,group)==-763*16
    assert [dot(c,S[j:]) for j in range(5)]==[0]*5
    assert [dot(c,E[j:]) for j in range(4)]==[0]*4
    next_D=[dot(c,E[4:]+[e]) for e in (0,1)]
    assert next_D==[28,19] and all(x%16 for x in next_D)
    assert [i for i in range(16) if dot(c,E[4:]+[i])%16==0]==[12]
    print("recovered | height h=-763 | positive mass 289 | trial D:",next_D)
    return {"order":"rows with group72=true, in increasing order of h",
            "alpha":LIFT,"c":c,"h":-763,"Z_0_to_4":[0]*5,"D_0_to_3":[0]*4,
            "trial_D4_for_0_and_1":next_D}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--export",action="store_true")
    opt=p.parse_args()
    shortest_checks()
    S,E=trajectory(STARTS[0])
    assert S[0]%2==1 and S[1]%2==0
    rows=centered(S,E)
    cert=rank_certificate(rows)
    traces,sizes=trace_checks(rows,S,E)
    lift=recover(rows,S,E)
    if opt.export:
        dest=Path(__file__).with_name("L36_certificate.json")
        meta={
            "description":"L36 exact integer witnesses. Parse decimal strings as integers. Index origin 0.",
            "start_t":str(STARTS[0]),"state_s":[str(s) for s in S],
            "digits_e":"".join(map(str,E)),
            "columns":"i=0..52. weights w_i in [0,26]. c_i=w_i-13. h=sum_i c_i*27^i*16^(52-i)/11.",
            "D":"D_j=sum_i c_i e_(i+j), j=0..3. Differences of D give pair comparisons.",
            "subfamily":"h = 1 modulo 16 (marked group72).",
            "total_weight":13*53,"weighted_sum":str(13*sum(S[:53])),
            "recovered_relation":lift,
            "scaled_rank_by_v_group_size_rank":cert,
            "trace_count_largest_class_tied_pairs":sizes
        }
        with dest.open("x",encoding="utf-8",newline="\n") as f:
            f.write('{\n  "metadata": '+json.dumps(meta,ensure_ascii=False)+',\n  "rows": [\n')
            for k,h in enumerate(sorted(rows)):
                data={"h":h,"group72":(h-1)%16==0,
                      "w":[13+x for x in rows[h]],"D":traces[h]}
                if k: f.write(",\n")
                f.write("    "+json.dumps(data,separators=(",",":")))
            f.write("\n  ]\n}\n")
        with dest.open(encoding="utf-8") as f:
            test=json.load(f)
        assert len(test["rows"])==941
        assert test["metadata"]["recovered_relation"]==lift
        for r in test["rows"]:
            assert r["w"]==[x+13 for x in rows[r["h"]]]
        print("saved",dest.name)
    print("All finite checks passed.")


if __name__=="__main__":
    main()
