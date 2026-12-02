# Verification checks for note 19. Exact arithmetic except block C1b (mpmath).
from fractions import Fraction as Fr
from math import factorial as f, comb
import mpmath as mp

def v(p, x):
    x = Fr(x)
    if x == 0: return 10**9
    n, d, k = x.numerator, x.denominator, 0
    while n % p == 0: n //= p; k += 1
    while d % p == 0: d //= p; k -= 1
    return k

print("C1a: item 1 exceptional point. f_{1,0}(-1) = int_0^1 t e^t dt = sum 1/(n!(n+2))")
s = sum(Fr(1, f(n)*(n+2)) for n in range(60))
print("   1 - partial sum =", float(1 - s))
mp.mp.dps = 40
print("C1b: quadrature", mp.quad(lambda t: t*mp.e**t, [0, 1]))
print("   general: int_0^1 t^a e^{-zt} dt = a!/z^{a+1} (1 - e^{-z} e_a(z)), test a=3, z=0.7")
a, z = 3, mp.mpf('0.7')
lhs = mp.quad(lambda t: t**a*mp.e**(-z*t), [0, 1])
rhs = mp.factorial(a)/z**(a+1)*(1 - mp.e**(-z)*sum(z**i/mp.factorial(i) for i in range(a+1)))
print("   diff", lhs - rhs)

print("C6: thresholds")
def T(N): return Fr(f(N), 10*(N+1)*72**N)
print("   Thm16.1 bound >1 at N=200:", T(200) > 1, float(T(200)), " at N=199:", T(199) > 1, float(T(199)))
print("   first N>=74 with bound>1:", next(N for N in range(74, 400) if T(N) > 1))
print("   bound increasing for N>=74:", all(T(N+1) > T(N) for N in range(74, 400)), "; N=73->74:", T(74) > T(73))
print("   any N<200 with bound>1:", [N for N in range(0, 200) if T(N) > 1])
def U(N): return Fr(f(N), 4*12**N)
print("   Cor16.5 bound >1 first at N =", next(N for N in range(12, 100) if U(N) > 1), "; N<=31 with bound>1:", [N for N in range(32) if U(N) > 1])

print("C5: Shapiro Cor 3.3 and Prop 12.1 at p=2 (and p=3 as control)")
def series_exp(poly, K):
    # exp of polynomial (dict deg->coef) up to z^K via y' = poly' y
    dp = {d-1: c*d for d, c in poly.items()}
    y = [Fr(1)] + [Fr(0)]*K
    for n in range(K):
        y[n+1] = sum(c*y[n-d] for d, c in dp.items() if n-d >= 0)/(n+1)
    return y
for p, K in ((2, 420), (3, 300)):
    B = series_exp({1: Fr(1), p: Fr(1, p)}, K)
    C = series_exp({1: Fr(-1), p: Fr(-1, p)}, K)
    res = []
    for n in (1, 2, 3, 4, 5, 6, 8, 9):
        I = sum(B[k]*f(n+k-1) for k in range(K+1-n))
        exp_ = Fr(0) if n % p else Fr((-1)**(n//p)*p**(n//p-1)*f(n//p-1))
        res.append((n, v(p, I-exp_)))
    print("   p=%d: (n, v_p(I_n - predicted)) =" % p, res)
    # Lambda(C/(1+z)) versus W_p
    h = [sum((-1)**(m-i)*C[i] for i in range(m+1)) for m in range(K+1)]
    Lam = sum((-1)**a_*p**(a_-1)*f(a_-1)*h[a_*p-1] for a_ in range(1, K//p))
    W = sum((-1)**k*f(k) for k in range(400))
    print("   p=%d: v_p(Lambda(C/(1+z)) - W_p) =" % p, v(p, Lam-W), "; v_p(Lambda(C)-1) =",
          v(p, sum((-1)**a_*p**(a_-1)*f(a_-1)*C[a_*p-1] for a_ in range(1, K//p)) - 1))
    print("   p=%d: min over k<=K of v_p(C_k) + k/(p-1) - k(p-1)/p^2 =" % p,
          float(min(v(p, C[k]) + Fr(k, p-1) - Fr(k*(p-1), p*p) for k in range(K+1))))

print("C6b: Theorem 16.1 pairings, N=2 and N=3 (exact via Mellin moments of h)")
# h0 = e^{-2x} sum_{i,j} C(N,i)C(N,j) N!(N+j)!/(j!(i+j)!) (-2x)^{i+j}; moments int x^k h0 = sum coef * (k+m)!/2^{k+m+1}
for N in (2, 3, 5):
    co = {}
    for i in range(N+1):
        for j in range(N+1):
            co[i+j] = co.get(i+j, 0) + Fr(comb(N, i)*comb(N, j)*f(N)*f(N+j), f(j)*f(i+j))*(-2)**(i+j)
    mom = [sum(c*Fr(f(k+m), 2**(k+m+1)) for m, c in co.items()) for k in range(N+1)]
    print("   N=%d: moments k<N:" % N, mom[:N], " top/(N!^3/2^{N+1}) =", mom[N]/Fr(f(N)**3, 2**(N+1)))
