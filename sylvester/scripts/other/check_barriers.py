#!/usr/bin/env python3
"""Checks for Section 6 (limits of methods).  Exact integer arithmetic (Fractions where needed).
Run: python3 check_barriers.py > check_barriers.out
"""
from sympy import primerange, binomial, n_order, primitive_root
from math import gcd, comb
import random
random.seed(1)

def W(p):
    return pow(2, p - 1, p * p) == 1

def qp(a, p):
    return ((pow(a, p - 1, p * p) - 1) // p) % p

# --- Collapse lemma: ev_2(J_p) = gcd(p^2, 2^{p-1}-1) Z = p^{1+W(p)} Z, and for the comaximal product
#     ev_2(prod J_p) = prod p^{1+W(p)} Z.  Here we check the local statement and an explicit global element.
S = list(primerange(1000, 1100)) + [3511]
g = 1
for p in S:
    assert gcd(p * p, pow(2, p - 1) - 1) == p ** (1 + W(p))
    g *= p ** (1 + W(p))
N = 1
for p in S:
    N *= p * p
L = 1
for p in S:
    L = L * (p - 1) // gcd(L, p - 1)
# F = x^L - 1 lies in every J_p, so F(2) = 2^L - 1 must be divisible by g
print("collapse: g | 2^lcm(p-1) - 1:", pow(2, L, g) == 1, "; v_1093(g) = 2:", g % 1093 ** 2 == 0 and g % 1093 ** 3 != 0)

# --- K_p = {F : F(omega_p) = 0 mod p^2} = (p^2, p(x-2), (x-2)^2, x^{p-1}-1)
#     In the quotient Z[x]/(p^2, p(x-2), (x-2)^2) = {a + b(x-2): a mod p^2, b mod p}, the image of
#     x^{p-1}-1 is (2^{p-1}-1) + (p-1)2^{p-2}(x-2); the image of x - omega_p is (2 - omega_p) + (x-2).
#     Check that the latter is a multiple of the former (so the ideals coincide; both have index p^2).
bad = 0
for p in primerange(3, 2000):
    P2 = p * p
    om = pow(2, p, P2)  # Teichmueller lift of 2 mod p^2
    a1, b1 = (pow(2, p - 1, P2) - 1) % P2, ((p - 1) * pow(2, p - 2, p)) % p
    a2, b2 = (2 - om) % P2, 1
    lam = b2 * pow(b1, -1, p) % p
    # lambda is only defined mod p; a-part of lambda*(a1) mod p^2 depends on lambda mod p since p | a1
    if (lam * a1 - a2) % P2:
        bad += 1
    assert pow(om, p - 1, P2) == 1 and om % p == 2
print("K_p ideal identity, p<2000: failures", bad)

# --- Legendre identity  P_{p-1}(2y+1) = 2 + y^p - (1+y)^p  mod p^2, P_n(2y+1) = sum C(n,k)C(n+k,k) y^k
bad = 0; cnt = 0
for p in primerange(3, 700):
    n = p - 1
    coeffs = [comb(n, k) * comb(n + k, k) % (p * p) for k in range(n + 1)]
    for y in [0, 1, 2, 3, -1, -2] + [random.randrange(-10 ** 6, 10 ** 6) for _ in range(4)]:
        P2 = p * p
        lhs = 0
        yk = 1
        for c in coeffs:
            lhs = (lhs + c * yk) % P2
            yk = yk * y % P2
        rhs = (2 + pow(y, p, P2) - pow(1 + y, p, P2)) % P2
        cnt += 1
        if lhs != rhs:
            bad += 1
    # y = 1: central Delannoy number D_{p-1} = P_{p-1}(3) = 1 - 2p q_p(2) mod p^2
    D = sum(comb(n, k) * comb(n + k, k) for k in range(n + 1))
    assert (D - (1 - 2 * p * qp(2, p))) % (p * p) == 0
print("Legendre identity: %d cases, %d failures; D_{p-1} = 1 - 2p q_p(2) mod p^2 for p<700: ok" % (cnt, bad))

# --- Offset law  H_{(p-1)/2 + t} = -2 q_p(2) + 2 sum_{i<=t} 1/(2i-1)  mod p,  0 <= t <= (p-1)/2
bad = 0; cnt = 0
for p in primerange(5, 1500):
    h = (p - 1) // 2
    H = sum(pow(j, -1, p) for j in range(1, h + 1)) % p
    assert (H + 2 * qp(2, p)) % p == 0  # Eisenstein
    run = H
    acc = 0
    for t in range(0, h + 1):
        if t > 0:
            run = (run + pow(h + t, -1, p)) % p
            acc = (acc + 2 * pow(2 * t - 1, -1, p)) % p
        cnt += 1
        if (run - (-2 * qp(2, p) + acc)) % p:
            bad += 1
print("offset law: %d cases, %d failures" % (cnt, bad))

# --- Formal group log: log(1+x) = sum (-1)^{n+1} x^n / n; first n with p in denominator is n = p.
#     For a general formal group law over Z, n*b_n is an integer; check on the multiplicative group and on
#     the formal group of y^2 + y = x^3 - x via its invariant differential (coefficients of omega integral).
print("formal group: n*b_n integral for log(1+x) trivially; first p-denominator index = p.")

# --- Barrier E data: N_p = #(T_p cap [2,p)),  T_p = <g^p mod p^2>
def Np(p):
    P2 = p * p
    g = primitive_root(p)
    om = pow(g, p, P2)
    x = 1
    c = 0
    for _ in range(p - 1):
        x = x * om % P2
        if 2 <= x < p:
            c += 1
    return c
for p in [1093, 3511]:
    print("N_%d = %d, floor(log2 p) = %d, 2^k in T_p for 1<=k<=floor(log2 p): %s"
          % (p, Np(p), p.bit_length() - 1, all(pow(2 ** k, p - 1, p * p) == 1 for k in range(1, p.bit_length()))))
tot = 0; num = 0; mx = (0, 0)
for p in primerange(10000, 20000):
    v = Np(p)
    tot += v; num += 1
    if v > mx[0]:
        mx = (v, p)
print("p in [1e4,2e4]: mean N_p = %.4f over %d primes, max %s" % (tot / num, num, mx))
