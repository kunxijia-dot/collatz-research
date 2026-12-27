"""Independent right-to-left check. Python >=3.10, numpy and scipy.
No shared code with the PowerShell verifier. Run without -O.
"""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from collections import Counter
from math import prod
import numpy as np
from scipy.sparse import csr_matrix

if not __debug__:
    raise RuntimeError("Assertions required.")
# Each reversed path starts with an arbitrary final vertex of the original graph.
PRED=((0,2,7),(0,),(1,),(2,),(3,),(4,),(5,),(6,))
ONES=(0,1,0,1,0,0,0,0)
CAP={2:(2579,1000),4:(49,5),5:(207,10)}

def make(s):
    states=list(combinations_with_replacement(range(8),s))
    ids={v:i for i,v in enumerate(states)}
    src=[];dst=[]
    for k,v in enumerate(states):
        for nxt in product(*(PRED[j] for j in v)):
            src.append(k); dst.append(ids[tuple(sorted(nxt))])
    n=len(states)
    C=csr_matrix((np.ones(len(src),dtype=np.int64),(src,dst)),shape=(n,n))
    rowmax=int(C.sum(axis=1).max())
    assert rowmax==3**s
    w=np.array([sum(ONES[j] for j in v) for v in states],dtype=np.int16)
    return n,C,w[:,None]-w[None,:],ids[(0,)*s]

def reverse(s,steps=45):
    n,C,D,origin=make(s)
    c=s-1
    def space():
        return np.zeros((2*s-1,n,n),dtype=np.int64)
    # right carry v -> left carry u=(2v+D)/3. Exactly one v for each u,D.
    indices=[]
    for u in range(-c,c+1):
        numerator=3*u-D
        i,j=np.nonzero((numerator%2==0)&(np.abs(numerator)<=2*c))
        dest=(c+numerator[i,j].astype(np.int64)//2)*(n*n)+i*n+j
        indices.append((i.astype(np.int32),j.astype(np.int32),dest.astype(np.int32)))
    def apply(X):
        # Uniformly bound every intermediate value in signed int64.
        assert int(X.max())*3**(2*s)<2**63 and int(X.min())>=0
        Y=space()
        for k,(i,j,dest) in enumerate(indices):
            B=C @ (C @ X[k]).T
            Y.ravel()[dest]=B[j,i]
        return Y
    # Independent count of residues of graph words, without grouping.
    words=[(0,0)]
    W=space();W[:,origin,origin]=1
    for length in range(1,9):
        words=[(j,3*z+2**(length-1)*ONES[j]) for i,z in words
               for j in range(8) if i in PRED[j]]
        modulus=3**length
        S=Counter({0:1})
        for _ in range(s):
            T=Counter()
            for x,b in S.items():
                for _,z in words:T[(x+z)%modulus]+=b
            S=T
        W=apply(W)
        groups=list(combinations_with_replacement(range(8),s))
        def multiplicity(v):
            from math import factorial
            return factorial(s)//prod(factorial(z) for z in Counter(v).values())
        a=np.array([multiplicity(v) for v in groups],dtype=np.int64)
        assert len(words)**(2*s)<2**63
        assert int(a @ W[c] @ a)==sum(t*t for t in S.values())
    del W
    # A deterministic upper bound for A^n from A V <= (num/den) V.
    # Keep support, and use a proven upper bound for all row sums.
    X=space()+1
    num,den=CAP[s]
    lim=(2**63-1)//max(3**(2*s),num)
    # All rescalings are by positive numbers. No float arithmetic.
    # To avoid coarse rounding, after each step rescale to a large grid.
    for step in range(steps):
        Y=apply(X)
        mx=int(Y.max())
        if mx<lim:
            X=Y*(lim//mx)
        else:
            div=1+(mx-1)//lim
            X=(Y-1)//div+1
    Y=apply(X)
    assert int(X.max())*num<2**63
    # Compare against floor(num*X/den) to avoid overflow.
    assert np.all(Y<=((X*num)//den)), (s, int(np.count_nonzero(Y>((X*num)//den))))
    print("reverse",2*s,"states",X.size,"positive",np.count_nonzero(X),
          "upper",num,den,flush=True)

def logbounds(x):
    x=F(x)
    assert 1<=x<=4
    z=(x-1)/(x+1)
    n=60
    a=sum(2*z**(2*i+1)/(2*i+1) for i in range(n))
    return a,a+2*z**(2*n+1)/((2*n+1)*(1-z*z))
def constants():
    a,b=logbounds(2); c,d=logbounds(3); e,f=logbounds(F(3,2))
    alpha=f/a;Y=1-e/b
    G=F(1432,100)
    assert 2*(d/e)**2-1+b/c<G
    def rate(s):
        num,den=CAP[s]
        return d+logbounds(F(num,den)/2**(s-1))[1]+(s-1)*b-2*s*e
    P2=1-e/d;P4=rate(2)/c
    for t in (8,10):
        theta=Y/2+(F(1,2)-F(4,t))*P2+F(2,t)*(P4+rate(t//2)/e)
        power=alpha-(1-alpha-theta)/(G-1)
        assert power < (F(583,1000) if t==8 else F(58267,100000))
        print("moment",t,"theta",float(theta),"exponent",float(power))
def language():
    S={():F(1)}
    for n in range(1,23):
        S={w+(d,):min(F(1),F(3,2)*x-d) for w,x in S.items() for d in [0,1] if F(3,2)*x>d}
    for w in S:
        state=0
        for d in w:
            (state,)=[j for j in range(8) if state in PRED[j] and ONES[j]==d]
    print("length 22 true words covered",len(S))
if __name__=="__main__":
    constants()
    language()
    for s in CAP: reverse(s)
    print("PASS")

