"""Numerical/exact check of the Rivoal-type linear forms in 1, e^{-1}, Ein(1).

I_n = sum_{j,k} q_k p_j W_{k,j},  W_{k,j} = sum_m (-1)^m/(m!(m+k+1)(m+j+1)) = int_0^1 int_0^1 e^{-uv} u^k v^j
p_j = (-1)^j C(n,j) C(n+j,j)      (P_n(v) = (1/n!) d^n/dv^n [v^n (1-v)^n])
q_k = (-1)^k C(n,k) C(2n+k,n)     (Q_n(u) = (1/(n! u^n)) d^n/du^n [u^{2n} (1-u)^n])
Claim: I_n = sum_m (-1)^m/m! * ((m+2n)!/(m+3n+1)!)^2   (= Rivoal R_{n,0}(-1) up to sign)
"""
from fractions import Fraction as F
from math import comb, factorial, lcm
import mpmath as mp
import sympy as sp
mp.mp.dps = 500

def dn(n):
    r = 1
    for i in range(1, n + 1):
        r = lcm(r, i)
    return r

# sympy check of p_j, q_k for small n
t = sp.symbols('t')
for n in range(0, 6):
    P = sp.expand(sp.diff(t**n * (1 - t)**n, t, n) / sp.factorial(n))
    Q = sp.expand(sp.cancel(sp.diff(t**(2*n) * (1 - t)**n, t, n) / (sp.factorial(n) * t**n)))
    for j in range(n + 1):
        assert P.coeff(t, j) == (-1)**j * comb(n, j) * comb(n + j, j), (n, j)
        assert Q.coeff(t, j) == (-1)**j * comb(n, j) * comb(2*n + j, n), (n, j)
print("p_j, q_k closed forms OK (n<=5)")

# S_a = sig_a - tau_a e^{-1};  T_a = (a-1)! E + mu_a + nu_a e^{-1}
def ST(N):
    sig, tau, mu, nu = {1: 1}, {1: 1}, {1: 0}, {1: 0}
    for a in range(1, N):
        sig[a+1] = a * sig[a]
        tau[a+1] = a * tau[a] + 1
        mu[a+1] = a * mu[a] - sig[a]
        nu[a+1] = a * nu[a] + tau[a]
    return sig, tau, mu, nu

E = mp.nsum(lambda n: (-1)**(n+1) / (n * mp.factorial(n)), [1, mp.inf])
ei = mp.exp(-1)
# check S, T numerically
sig, tau, mu, nu = ST(40)
for a in range(1, 12):
    S = mp.nsum(lambda m: (-1)**m / (mp.factorial(m) * (m + a)), [0, mp.inf])
    T = mp.nsum(lambda m: (-1)**m / (mp.factorial(m) * (m + a)**2), [0, mp.inf])
    assert abs(S - (sig[a] - tau[a] * ei)) < mp.mpf(10)**-250
    assert abs(T - (factorial(a-1) * E + mu[a] + nu[a] * ei)) < mp.mpf(10)**-250
print("S_a, T_a recurrences OK (a<=11)")

def form(n):
    """return (C, A, B) rationals with I_n = C + A e^{-1} + B Ein(1)"""
    sig, tau, mu, nu = ST(n + 3)
    p = [(-1)**j * comb(n, j) * comb(n + j, j) for j in range(n + 1)]
    q = [(-1)**k * comb(n, k) * comb(2*n + k, n) for k in range(n + 1)]
    C = A = B = F(0)
    for j in range(n + 1):
        for k in range(n + 1):
            c = q[k] * p[j]
            if j == k:
                a = k + 1
                C += c * mu[a]; A += c * nu[a]; B += c * factorial(a - 1)
            else:
                s = F(c, j - k)
                C += s * (sig[k+1] - sig[j+1]); A += s * (-tau[k+1] + tau[j+1])
    return C, A, B

def Rseries(n):
    return mp.nsum(lambda m: (-1)**m / mp.factorial(m) *
                   (mp.factorial(m + 2*n) / mp.factorial(m + 3*n + 1))**2, [0, mp.inf])

print(" n | d_n*coeff integral | log10 max|int coeff| | log10 |Lambda_n| | log10 H_{n+1}|Lambda_n| | log10 H_n|Lambda_{n+1}|")
rows = []
for n in range(0, 41):
    C, A, B = form(n)
    I = mp.mpf(C.numerator) / C.denominator + mp.mpf(A.numerator) / A.denominator * ei + B * E
    R = Rseries(n)
    assert abs(I - R) < mp.mpf(10)**-20 * abs(R), (n, I, R)
    d = dn(n)
    ints = all((d * x).denominator == 1 for x in (C, A, B))
    assert ints, n
    H = max(abs(d * x) for x in (C, A, B))
    rows.append((n, d, H, d * abs(I)))
for i in range(len(rows) - 1):
    n, d, H, L = rows[i]
    H1, L1 = rows[i+1][2], rows[i+1][3]
    print(f"{n:2d} | yes | {mp.nstr(mp.log10(H), 6):>8} | {mp.nstr(mp.log10(L), 6):>9} | "
          f"{mp.nstr(mp.log10(H1 * L), 6):>8} | {mp.nstr(mp.log10(H * L1), 6):>8}")
print("I_n = sum_m (-1)^m/m! ((m+2n)!/(m+3n+1)!)^2 verified to relative 1e-20, n<=40")
print("Note: denominators d_n = lcm(1..n) suffice for all n<=40")
