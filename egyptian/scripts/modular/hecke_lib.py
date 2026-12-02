"""Cohen's form of the Eichler-Selberg / Hijikata trace formula for T_n on S_k(Gamma0(N)), trivial character.
(H. Cohen, Trace des operateurs de Hecke sur Gamma0(N), Sem. Th. Nombres Bordeaux 1976-77, exp. 4;
 Cohen-Stromberg, Modular Forms: A Classical Approach, Thm 12.4.11.)
Exact arithmetic with Fractions.  chi = principal character mod N (so chi(x)=0 if gcd(x,N)>1)."""
from fractions import Fraction as F
from math import gcd, isqrt
from functools import lru_cache
from sympy import factorint, divisors, totient

def psi(N):
    r = N
    for p in factorint(N): r = r // p * (p + 1)
    return r

@lru_cache(None)
def h_prim(D):
    """number of SL2(Z)-classes of primitive positive definite forms of discriminant D<0"""
    c = 0; a = 1
    while 3 * a * a <= -D:
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a): continue
            cc = (b * b - D) // (4 * a)
            if cc < a or (cc == a and b < 0): continue
            if gcd(gcd(a, abs(b)), cc) == 1: c += 1
        a += 1
    return c

def h_w(D):
    """h(D)/(w(D)/2): weighted class number of the order of discriminant D"""
    w = {-3: 3, -4: 2}.get(D, 1)
    return F(h_prim(D), w)

def is_disc(D): return D % 4 in (0, 1)

def H(n):
    """Hurwitz class number H(n), H(0) = -1/12"""
    if n == 0: return F(-1, 12)
    if n % 4 in (1, 2): return F(0)
    D = -n; s = F(0)
    for f in range(1, isqrt(n) + 1):
        if D % (f * f) == 0 and is_disc(D // (f * f)): s += h_w(D // (f * f))
    return s

def chi0(x, N): return 1 if gcd(x, N) == 1 else 0

def mu(t, f, n, N):
    Nf = gcd(N, f); s = 0
    for x in range(N):
        if (x * x - t * x + n) % (Nf * N) == 0 and (2 * x - t) % Nf == 0:
            s += chi0(x, N)
    return F(psi(N), psi(N // Nf)) * s

def Pk(t, n, k):
    """(rho^{k-1}-rhobar^{k-1})/(rho-rhobar), rho+rhobar=t, rho*rhobar=n  (= Chebyshev U_{k-2} scaled)"""
    a, b = 0, 1  # P_1 = 0? use recursion u_m = t u_{m-1} - n u_{m-2}, u_0=0,u_1=1 ; want u_{k-1}
    for _ in range(k - 2): a, b = b, t * b - n * a
    return b

def A1(n, N, k):
    r = isqrt(n)
    if r * r != n: return F(0)
    return F(n) ** (F(k, 2) - 1) * chi0(r, N) * F(k - 1, 12) * psi(N) if k % 2 == 0 else None

def elliptic_weight(t, n, N):
    """W(t) = sum_f h_w((t^2-4n)/f^2) mu(t,f,n;N)  (weighted count of Gamma0(N)-classes of elliptic
    elements of trace t in Delta_n(N); = H(4n-t^2) at N=1)"""
    D = t * t - 4 * n; s = F(0); f = 1
    while f * f <= -D:
        if D % (f * f) == 0 and is_disc(D // (f * f)): s += h_w(D // (f * f)) * mu(t, f, n, N)
        f += 1
    return s

def A2(n, N, k, per_t=False):
    terms = {}
    t = 0
    tmax = isqrt(4 * n - 1) if n > 0 else -1
    for t in range(-tmax, tmax + 1):
        terms[t] = -F(1, 2) * Pk(t, n, k) * elliptic_weight(t, n, N)
    return terms if per_t else sum(terms.values(), F(0))

def A3(n, N, k):
    s = F(0)
    for d in divisors(n):
        m = min(d, n // d) ** (k - 1); inner = 0
        for tau in divisors(N):
            g = gcd(tau, N // tau)
            if (n // d - d) % g: continue
            if gcd(d, tau) == 1 and gcd(n // d, N // tau) == 1:   # chi0(y_tau)
                inner += int(totient(g))
        s += m * inner
    return -F(1, 2) * s

def A4(n, N, k):
    if k != 2: return F(0)
    return F(sum(t for t in divisors(n) if gcd(N, n // t) == 1))

def trace(n, N, k):
    return A1(n, N, k) + A2(n, N, k) + A3(n, N, k) + A4(n, N, k)

def cusps(N): return sum(int(totient(gcd(d, N // d))) for d in divisors(N))
def eps2(N):
    return sum(1 for x in range(N) if (x * x + 1) % N == 0) if N > 1 else 1
def eps3(N):
    return sum(1 for x in range(N) if (x * x + x + 1) % N == 0) if N > 1 else 1
def genus(N):
    return 1 + F(psi(N), 12) - F(eps2(N), 4) - F(eps3(N), 3) - F(cusps(N), 2)
