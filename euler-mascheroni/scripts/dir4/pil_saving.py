"""Direction 4: hidden common factors in Hessami Pilehrood approximants
Q_n^a = sum C(n,k)^a k!,  P_n^a = sum C(n,k)^a k! (a H_{n-k} - (a-1) H_k)   (VAW 2404.09799 eq. near ref [18]).
Integer form: d_n Q_n gamma - d_n P_n.  g_n = gcd(d_n Q_n, d_n P_n) is the extra saving.
Report log g_n / log n!, quality r(n) with and without the saving."""
from fractions import Fraction as Fr
from math import comb, factorial, lcm, gcd, log
import mpmath as mp, sys
mp.mp.dps = 3000
G = +mp.euler
def run(a, ns):
    H = [Fr(0)]
    for k in range(1, max(ns)+1): H.append(H[-1] + Fr(1, k))
    d = 1; dl = [1]
    for k in range(1, max(ns)+1): d = lcm(d, k); dl.append(d)
    for n in ns:
        Q = sum(comb(n, k)**a*factorial(k) for k in range(n+1))
        P = sum(comb(n, k)**a*factorial(k)*(a*H[n-k] - (a-1)*H[k]) for k in range(n+1))
        dn = dl[n]; A = dn*Q; B = P*dn
        assert B.denominator == 1
        B = B.numerator; g = gcd(A, B)
        err = abs(Q*G - mp.mpf(P.numerator)/P.denominator)
        L = err*dn
        lnf = log(factorial(n))
        r0 = -float(mp.log(L/A))/log(A) if False else -float(mp.log(err/Q))/float(mp.log(A))
        rg = -float(mp.log(err/Q))/float(mp.log(mp.mpf(A)/g))
        print(f"a={a} n={n:4d} log g/log n!={log(g)/lnf:6.3f}  log(den(P/Q)*?)  ln|Q g - P|={float(mp.log(err)):9.1f}  ln(d_nQ)={log(A):9.1f}  r={r0:6.3f}  r_with_saving={rg:6.3f}  g_n={g if g<10**12 else '~e%.0f'%log(g)}", flush=True)
for a in (4, 5):
    run(a, [50, 100, 200])
