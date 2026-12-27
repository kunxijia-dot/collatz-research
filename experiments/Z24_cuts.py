"""Direct small cases for the analytic steps. Python 3.10+, no third-party modules."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product
if not __debug__:
    raise RuntimeError("Assertions required.")

beta=F(3,2)
def true_words(m):
    # Endpoint after each prefix. This calculation uses no graph.
    states={():F(1)}
    for _ in range(m):
        states={w+(d,):min(F(1),beta*r-d)
                for w,r in states.items() for d in (0,1) if beta*r>d}
    return states

def cuts(m,locations):
    exact=true_words(m)
    r=F(1)
    bound=[]
    for _ in range(m):
        bound.append(int(beta*r))
        r=beta*r-bound[-1]
    groups=defaultdict(lambda:[set() for _ in range(len(locations)-1)])
    classes=set()
    for w,end in exact.items():
        # Compare modular residue formula with actual integer iteration.
        n=-sum(d*2**j*pow(3,-j-1,2**m) for j,d in enumerate(w))%2**m
        classes.add(n)
        state=0
        path=[state]
        for d in w:
            assert d==n%2 and d<=bound[state]
            n=(3*n+d)//2
            state=state+1 if d==bound[state] else 0
            path.append(state)
        parts=groups[tuple(path[j] for j in locations[1:-1])]
        for k,(a,b) in enumerate(zip(locations,locations[1:])):
            parts[k].add(w[a:b])
    assert len(classes)==len(exact)
    joined=[sum(chunks,()) for pieces in groups.values() for chunks in product(*pieces)]
    assert len(joined)==len(exact) and set(joined)==set(exact)
    print("cuts",m,"words",len(joined),"groups",len(groups))

def first_power(base,limit,strict=True):
    j=0
    z=F(1)
    while z<limit or (strict and z==limit):
        j+=1
        z*=base
    return j

def phase(H):
    a=first_power(2,H)
    c=first_power(3,H)
    B=first_power(beta,5*H)
    L=a+1
    ranges=[]
    for _ in range(2):
        U=L+B+first_power(beta,2**L,False)
        ranges.append((L,U-B))
        L=U
    m=L+c
    x=[F(0)]+[F(pow(3,-(m-i+1),2**i),2**i) for i in range(1,m+2)]
    assert all((3*x[i]-2*x[i+1]).denominator==1 for i in range(1,m+1))
    def labels(i,b):
        seen=set()
        for h in range(H+1):
            y=h*x[i+b]%1
            name=0
            for k in reversed(range(i,i+b)):
                delta=3*h*x[k]-2*y
                assert delta.denominator==1
                digit=int(delta)%3
                y=(2*y+digit)/3
                assert (y-h*x[k]).denominator==1
                name=name*3+digit
            assert name not in seen
            seen.add(name)
    used=set(range(1,a+1))|set(range(m-c+1,m+1))
    labels(m-c+1,c)
    for l,r in ranges:
        def separated(i):
            for h in range(1,H+1):
                z=h*x[i]%1
                if min(z,1-z)<beta**(-B):
                    return False
            return True
        i=next(k for k in range(l,r+1) if separated(k))
        assert used.isdisjoint(range(i,i+B))
        used.update(range(i,i+B))
        labels(i,B)
    assert len(used)==a+c+2*B
    print("labels H",H,"m",m,"lengths",a,B,B,c)

if __name__=="__main__":
    cuts(14,[0,2,4,5,8,9,12,14])
    cuts(22,[0,2,4,9,11,14,16,22])
    for H in (2,3,4,7,8,9,16,27,32,63,81,128,243,512,1000):
        phase(H)
    print("PASS")

