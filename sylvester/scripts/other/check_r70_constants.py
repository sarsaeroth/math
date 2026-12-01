# Round 70: independent re-check of Lemma S (sizes of the Aurifeuillian halves) and of the
# constants of Theorem 3.13 (hand 1.6479, exact 2.2663, computer-assisted 2.5679).
# Written independently of the round-70 agent scripts (b1_aursize.gp, b2_density_split.gp).
# Exact integer / rational arithmetic throughout, except the value of A and K (mpmath, 40 digits).
from fractions import Fraction
from itertools import combinations
from math import gcd
import mpmath as mp
from sympy import factorint, primerange, totient, mobius, divisors, isprime

mp.mp.dps = 40

# ---------------------------------------------------------------- Lemma S
K = mp.mpf(1)
for k in range(1, 400):
    K /= (1 - mp.mpf(2) ** (-mp.mpf(k) / 2)) ** 2
print("K = prod_k (1-2^{-k/2})^{-2} =", mp.nstr(K, 12), "  log2 K =", mp.nstr(mp.log(K, 2), 8))

def gmul(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])

def gpow(a, n):
    r = (1, 0)
    for _ in range(n):
        r = gmul(r, a)
    return r

def gdiv(a, b):  # exact division in Z[i]
    n = b[0]*b[0]+b[1]*b[1]
    c = gmul(a, (b[0], -b[1]))
    assert c[0] % n == 0 and c[1] % n == 0
    return (c[0]//n, c[1]//n)

def phi_at(m, z):  # Phi_m(z) = prod_{k|m} (z^k-1)^{mu(m/k)}, exact in Z[i]
    num, den = (1, 0), (1, 0)
    for k in divisors(m):
        mu = mobius(m//k)
        zk = gpow(z, k); f = (zk[0]-1, zk[1])
        if mu == 1: num = gmul(num, f)
        elif mu == -1: den = gmul(den, f)
    return gdiv(num, den)

def phi_int(n, x=2):
    num, den = 1, 1
    for k in divisors(n):
        mu = mobius(n//k)
        if mu == 1: num *= x**k - 1
        elif mu == -1: den *= x**k - 1
    assert num % den == 0
    return num // den

lo, hi, bad = 0.0, 0.0, 0
log2K = float(mp.log(K, 2))
for m in range(3, 1200, 2):
    a = phi_at(m, (1, 1)); b = phi_at(m, (-1, 1))
    Np = a[0]**2 + a[1]**2; Nm = b[0]**2 + b[1]**2
    if Np * Nm != phi_int(4*m): bad += 1
    ph = int(totient(m))
    for N in (Np, Nm):
        r = float(mp.log(N, 2)) - ph if N > 0 else -1e9
        lo, hi = min(lo, r), max(hi, r)
        if abs(r) > log2K: bad += 1
print("Lemma S, odd m in [3,1200): failures", bad, "; log2(N_pm) - phi(4m)/2 in [%.4f, %.4f]" % (lo, hi),
      "(allowed +-%.4f)" % log2K)

# ---------------------------------------------------------------- densities
def jacobi(a, n):
    assert n > 0 and n % 2 == 1
    a %= n; s = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): s = -s
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: s = -s
        a %= n
    return s if n == 1 else 0

def eps(j, k):  # (M_{e_j}/M_j), e_j = k^{-1} mod j, computed directly from the integers
    if j == 1: return 1
    e = pow(k, -1, j) if j > 1 else 0
    if e == 0: e = j  # j | ... cannot happen for gcd(k,j)=1, j>1
    return jacobi(2**e - 1, 2**j - 1)

def rad_odd(T):
    r = 1
    for p in factorint(T):
        if p != 2: r *= p
    return r

def W(T): return Fraction(1, 2*T*rad_odd(T))

KK = 30
def cK(T):
    """Pr(S good), S random subset of odd primes < 2K not dividing T (p w.p. 1/p).
    Only primes < KK can matter (k < KK; t < 2KK/T <= 20 for T >= 3), so enumerate those."""
    Tpr = set(factorint(T))
    rel = [p for p in primerange(3, KK) if p not in Tpr]
    tot = Fraction(0)
    for r in range(len(rel)+1):
        for S in combinations(rel, r):
            pr = Fraction(1)
            for p in rel:
                pr *= Fraction(1, p) if p in S else 1 - Fraction(1, p)
            allowed = {2} | Tpr | set(S)
            ts = [t for t in range(1, 2*KK) if T*t < 2*KK and mobius(t) != 0 and set(factorint(t)) <= allowed]
            good = False
            for k in range(3, KK, 2):
                if gcd(k, T) > 1 or any(k % p == 0 for p in S): continue
                v = 1
                for t in ts: v *= eps(T*t, k)
                if v == -1: good = True; break
            if good: tot += pr
    return tot

def c_adm(T):
    """Pr(exists odd k in (T/2,T), gcd(k,T)=1, no prime factor of k in S); S over odd primes < T not dividing T."""
    cands = [k for k in range(T//2+1, T) if k % 2 and gcd(k, T) == 1]
    if not cands: return Fraction(0)
    rel = sorted({p for k in cands for p in factorint(k)})
    fail = Fraction(0)
    for r in range(len(rel)+1):
        for S in combinations(rel, r):
            if all(any(k % p == 0 for p in S) for k in cands):
                pr = Fraction(1)
                for p in rel: pr *= Fraction(1, p) if p in S else 1 - Fraction(1, p)
                fail += pr
    return 1 - fail

def floor20(x):  # round a nonnegative rational down to a multiple of 1e-20
    return Fraction((x.numerator * 10**20) // x.denominator, 10**20)

S4, Sn = Fraction(0), Fraction(0)
for T in range(1, 200001):
    if T <= 2: c = Fraction(1)
    elif T <= 30: c = max(cK(T), c_adm(T))
    elif T <= 60: c = c_adm(T)
    else:
        # Bertrand: a prime q in (T/2,T) exists, is odd, coprime to T, and fails only if q in S
        c = 1 - Fraction(2, T)
    w = floor20(W(T) * c)
    if T % 4 == 2: S4 += w
    else: Sn += w
A = mp.zeta(2)*mp.zeta(3)/mp.zeta(6)
print("A =", mp.nstr(A, 15), " A/3 =", mp.nstr(A/3, 12), " A/6 =", mp.nstr(A/6, 12))
print("sum over T != 2 mod 4:", mp.nstr(mp.mpf(Sn.numerator)/Sn.denominator, 15))
print("c4 = sum over T == 2 mod 4 (d = 4m):", mp.nstr(mp.mpf(S4.numerator)/S4.denominator, 15))
tot = Sn + S4
print("total (round-69 value 1.294606):", mp.nstr(mp.mpf(tot.numerator)/tot.denominator, 15))
c1 = A/3 + mp.mpf(Sn.numerator)/Sn.denominator
c4 = mp.mpf(S4.numerator)/S4.denominator
a = mp.mpf(150797)/10**6
hand = A/3 + mp.mpf(1)/2 + 2*mp.mpf(1)/4
print("hand  C' = A/3 + W(1) + 2W(2)   =", mp.nstr(hand, 10), "  3C' =", mp.nstr(3*hand, 8), " (ln: ", mp.nstr(3*hand/mp.log(2), 8), ")")
print("exact C' = c1 + 2 c4           =", mp.nstr(c1+2*c4, 10), "  3C' =", mp.nstr(3*(c1+2*c4), 8), " (ln: ", mp.nstr(3*(c1+2*c4)/mp.log(2), 8), ")")
print("comp  C' = c1 + 2 c4 + 2a      =", mp.nstr(c1+2*c4+2*a, 10), "  3C' =", mp.nstr(3*(c1+2*c4+2*a), 8), " (ln: ", mp.nstr(3*(c1+2*c4+2*a)/mp.log(2), 8), ")")
print("old: c1+c4 =", mp.nstr(c1+c4, 10), "  c1+c4+a =", mp.nstr(c1+c4+a, 10))
print("ceilings: A =", mp.nstr(A, 8), " 7A/6 =", mp.nstr(7*A/6, 8), " 3A/2 =", mp.nstr(3*A/2, 8), " 9A/2 =", mp.nstr(9*A/2, 8))

# ---------------------------------------------------------------- reduction check
# For d = 4m (m odd), d <= 1300, compare the predicate "good" (from T(d) and the primes of d) with a direct
# Jacobi computation (M_e / Phi_d(2)) = -1 for some odd k in [3,30) coprime to d.
mism, cnt, cert = 0, 0, 0
for m in range(3, 326, 2):
    d = 4*m
    fac = factorint(d); T = 1
    for p, e in fac.items(): T *= p**(e-1)
    if T < 3 or T > 30: continue
    Phi = phi_int(d)
    direct = any(jacobi(2**pow(k, -1, d) - 1, Phi) == -1 for k in range(3, KK, 2) if gcd(k, d) == 1)
    S = set(p for p in fac if p != 2 and p not in factorint(T) and p < 2*KK)
    allowed = {2} | set(factorint(T)) | S
    ts = [t for t in range(1, 2*KK) if T*t < 2*KK and mobius(t) != 0 and set(factorint(t)) <= allowed]
    pred = False
    for k in range(3, KK, 2):
        if gcd(k, T) > 1 or any(k % p == 0 for p in S): continue
        v = 1
        for t in ts: v *= eps(T*t, k)
        if v == -1: pred = True; break
    # the predicate ignores primes of d >= 2K; direct uses all of d.  When all primes of d outside T are < 2K
    # or > k, both must agree on k's that are coprime to d.
    cnt += 1; cert += direct
    if pred and not direct: mism += 1
print("d=4m<=1300 with 3<=T(d)<=30:", cnt, " directly certified:", cert, " predicate-good but not certified:", mism)
