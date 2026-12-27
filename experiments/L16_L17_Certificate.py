"""Independent exact checks for the second L16-L17 review (Python >=3.9).
Run directly, without -O. No imports from the first implementation are used.
This certifies finite inequalities and examples, not asymptotic estimates.
"""
from collections import Counter
from fractions import Fraction as F
from math import gcd

if not __debug__:
    raise RuntimeError("Run without -O.")

D12 = tuple(r for r in range(16) if r % 4 != 3)

def sylvester(P, D, cap):
    """Certify |phi(v/P)| < cap (v=1,...,P-1) with integer matrices."""
    k = len(D)
    g = gcd(*(d-D[0] for d in D))
    letters = [(d-D[0])//g for d in D]
    diff = Counter((r-s) % P for r in letters for s in letters)
    u, v = cap.numerator, cap.denominator
    # C is convolution by the sum of unit masses at the letters.
    # A = (k*u)^2 I - v^2 C^T C. Restrict to the zero-sum subspace.
    def A(i,j):
        return (k*u)**2*(i==j) - v**2*diff[(i-j)%P]
    mat = [[A(i,j)-A(i,0)-A(0,j)+A(0,0) for j in range(1,P)]
           for i in range(1,P)]
    prev = 1
    for h in range(P-1):
        pivot = mat[h][h]
        assert pivot > 0, (P,k,h,pivot)
        for i in range(h+1,P-1):
            for j in range(h+1,P-1):
                z = pivot*mat[i][j] - mat[i][h]*mat[h][j]
                mat[i][j], rem = divmod(z,prev)
                assert rem == 0
        prev = pivot
    return P-1

def exp_interval(x):
    """For rational 0 <= x < 50, enclose exp(x) by rational endpoints."""
    assert 0 <= x < 50
    n = 196
    term = total = F(1)
    for i in range(1,n+1):
        term = term*x/i
        total += term
    return total, total+(term*x/(n+1))/(1-x/(n+2))

def constants(P,q,D,cap,R,eta,A,B):
    assert P>q>1 and gcd(P,q)==1
    assert len(set(x%q for x in D))==len(D)>=2
    assert 0<cap<1 and 0<eta<1 and R>1
    pivots = sylvester(P,D,cap)
    # R > log(P)/log(P/q). This test uses only integer powers.
    a, d = R.numerator, R.denominator
    assert P**(a-d)>q**a
    # A < log(1/eta), B < log(1/cap), A*B > log(R).
    assert A>0 and B>0
    assert exp_interval(A)[1]*eta < 1
    assert exp_interval(B)[1]*cap < 1
    assert exp_interval(A*B)[0]>R
    print(P,q,len(D), "positive minors",pivots,"eta",eta, "PASS")

def h2c_extra():
    # The second proof uses a tighter root cap and concrete block parameters.
    assert sylvester(27,D12,F(5241,10000))==26
    t = F(24,43)
    assert 1-t**2/2+t**4/24 < F(7,8)
    assert F(5241,10000)+56*F(16,27)**25 < F(21,40)
    B0, R, eps, eta = F(8,5), F(63,10), F(1,50), F(1,20)
    assert exp_interval(F('0.6443'))[1] < F(40,21)
    assert B0*(1-eps)*F('0.6443')>1
    assert R**8 < 20**5
    assert eta*eps*B0/2*F(1,8)==F(1,10000)
    print("H2-C explicit parameters: PASS")

def survive(n,m,shift):
    for _ in range(m):
        if n%4==3:
            return False
        n=shift+(27*(n-shift)+15)//16
    return True

def translation_test():
    for m in range(1,6):
        Q = 16**m
        old = {r for r in range(Q) if survive(r,m,0)}
        new = {r for r in range(Q) if survive(r,m,4)}
        assert len(old)==len(new)==12**m
        assert {(r+4)%Q for r in old} == new
        T = Q//4
        assert all((r+T)%Q in old for r in old)
        assert any((r+T//2)%Q not in old for r in old)
        assert sum(r<T for r in old)==12**m//4
        if m>=4:
            assert old.isdisjoint(range(1,5))
            assert new.intersection(range(1,5))=={4}
        print("shift",m,len(old),"minimal period",T,"PASS")

def triple_check():
    # Integer Syracuse steps from the 16 positive odd representatives.
    expected = {(1,1,2):(7,4), (1,2,1):(27,6), (2,1,1):(9,9)}
    found={}
    for x in range(1,32,2):
        y=x
        word=[]
        for _ in range(3):
            y=3*y+1
            t=0
            while y%2==0:
                t+=1
                y//=2
            word.append(t)
        w=tuple(word)
        if w in expected:
            assert w not in found
            found[w]=(x,16*((y+1)//2)-27*((x+1)//2))
    assert found==expected
    print("Syracuse blocks",found,"PASS")

if __name__=='__main__':
    constants(27,16,D12,F(21,40),F(63,10),F(1,20),F('2.995'),F('0.6443'))
    constants(27,16,(4,6,9),F(889,1000),F(63,10),F(1,10**7),F('16.118'),F('0.1176'))
    constants(4,3,(0,1),F(177,250),F(241,50),F(1,100),F('4.605'),F('0.3453'))
    constants(9,8,(0,1),F(47,50),F(187,10),F(1,10**21),F('48.354'),F('0.0618'))
    h2c_extra()
    triple_check()
    translation_test()
    print("All exact finite checks passed.")

