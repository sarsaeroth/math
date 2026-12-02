"""Tests for the preprint, Section 6 (Lehmer numbers: Lemmas 6.3, 6.5, 6.6).

Each test checks one stated identity or inequality, on random cases.
  L1  r_L(fy) = (j(y)(y-1)+1)/f, where j(y) in [0, f*phi(f)) is the CRT residue
      j = -ybar (mod phi(f)), j = -(y-1)bar (mod f); and the phase formula
      r_L/phi(d) = j/(f m) + 1/(f m (y-1)),
      j/(f m) = -(f y)bar/m - (m (y-1))bar/f  (mod 1).
      Cases with gcd(phi(f), y-1) large are forced in.
  L2  Divisibility equivalence: phi(fy) | fyk - 1  <=>  f k - 1 = j (y-1), phi(f) | j y + 1.
      (brute force over k, no coprimality assumed beyond y prime, y not dividing f)
  L3  Complete sum factorization into two Kloosterman sums, the Weil-Estermann
      bound tau(q) gcd(a,b,q)^{1/2} q^{1/2} for each, and the u = 0 value c_m(h) c_f(h).
  L4  Reduction: if phi(d) | n - 1, d | n, n < d phi(d), then n = d r_L(d)
      (synthetic: all k < phi(d) with phi(d) | dk-1 enumerated; exactly one, = r_L(d)).
  L5  Elementary count: #{y in [P,2P] : (y,m)=1,(y-1,f)=1, j(y) <= eta f m}
      <= floor(eta f m) * (P/(f m) + 1) - zero when eta f m < 1 (j >= 1 for f >= 2).
  L6  The per-f bound of Lemma W_L, step 5 (explicit constants), on brute-force counts.
  L7  Gap lemma ingredient: for squarefree m | n, kphi(m) - m >= 1 when m/phi(m) < k
      is trivial; instead test Lemma D (density) on random sets satisfying the gap
      hypothesis q_{i+1} <= c q_1...q_i: every Y in [1,n] has a divisor in (Y/c, Y].
"""
import math
import random
from fractions import Fraction
import cmath
from sympy import factorint, isprime, totient, divisors, primerange, nextprime, divisor_count

random.seed(20261201)


def sqfree(n):
    return all(e == 1 for e in factorint(n).values())


def inv(a, q):
    return pow(a, -1, q) if q > 1 else 0


def rL(d):
    ph = int(totient(d))
    if ph == 1:
        return 0
    return inv(d % ph, ph)


def jres(f, y):
    m = int(totient(f))
    M = f * m
    # CRT: j = -ybar mod m, j = -(y-1)bar mod f
    a = (-inv(y % m, m)) % m if m > 1 else 0
    b = (-inv((y - 1) % f, f)) % f
    # combine by CRT (gcd(f, m) = 1): j = b + f * t, t = (a - b) * fbar mod m
    if m == 1:
        return b
    t = ((a - b) * inv(f % m, m)) % m
    return b + f * t


def lehmer_ok_f(f):
    """f squarefree with gcd(f, phi(f)) = 1."""
    return sqfree(f) and math.gcd(f, int(totient(f))) == 1


def rand_f(lo, hi):
    while True:
        f = random.randint(lo, hi)
        if f >= 2 and lehmer_ok_f(f):
            return f


def frac1(x):
    return x - math.floor(x)


fails = {k: 0 for k in ["L1", "L2", "L3", "L4", "L5", "L6", "L7"]}
counts = {k: 0 for k in fails}

# ---------------- L1 ----------------
for trial in range(400):
    f = rand_f(2, 3000)
    m = int(totient(f))
    # pick y prime with gcd(fy, phi(fy)) = 1; half the time force y = 1 mod big part of m
    for _ in range(200):
        if trial % 2 == 0 and m > 1:
            t = random.randint(1, 50)
            y = m * t * random.choice([1, 2, 4]) + 1
        else:
            y = random.randint(3, 10 ** 6)
        if isprime(y) and f % y != 0 and m % y != 0 and math.gcd(y - 1, f) == 1:
            break
    else:
        continue
    d = f * y
    ph = m * (y - 1)
    assert math.gcd(d, ph) == 1
    r = rL(d)
    j = jres(f, y)
    counts["L1"] += 1
    ok = (r * f == j * (y - 1) + 1) and 0 <= j < f * m
    lhs = Fraction(r, ph)
    ok &= lhs == Fraction(j, f * m) + Fraction(1, f * m * (y - 1))
    # CRT phase formula mod 1
    t1 = Fraction(inv((f * y) % m, m), m) if m > 1 else Fraction(0)
    t2 = Fraction(inv((m * (y - 1)) % f, f), f)
    ph_crt = -t1 - t2 + Fraction(1, f * m * (y - 1))
    ok &= (lhs - ph_crt).denominator == 1
    if not ok:
        fails["L1"] += 1
        print("L1 FAIL", f, y)
gl = []
print("L1 cases", counts["L1"], "fails", fails["L1"])

# ---------------- L2 ----------------
for trial in range(300):
    f = random.randint(2, 200)
    y = nextprime(random.randint(2, 400))
    if f % y == 0:
        continue
    m = int(totient(f))
    ph = m * (y - 1)
    for k in range(1, 3 * ph + 5):
        a = (f * y * k - 1) % ph == 0
        b = ((f * k - 1) % (y - 1) == 0) and ((((f * k - 1) // (y - 1)) * y + 1) % m == 0)
        counts["L2"] += 1
        if a != b:
            fails["L2"] += 1
            print("L2 FAIL", f, y, k)
print("L2 cases", counts["L2"], "fails", fails["L2"])


# ---------------- L3 ----------------
def e(x):
    return cmath.exp(2j * math.pi * x)


def kloos(a, b, q):
    if q == 1:
        return 1.0
    s = 0
    for t in range(q):
        if math.gcd(t, q) == 1:
            s += e(Fraction((a * t + b * inv(t, q)) % q, q))
    return s


maxratio = 0.0
for trial in range(150):
    f = rand_f(2, 120)
    m = int(totient(f))
    M = f * m
    h = random.randint(1, 60)
    u = random.randint(0, M - 1) if trial % 5 else 0
    # direct complete sum
    direct = 0
    for y in range(M):
        if math.gcd(y, m) == 1 and math.gcd(y - 1, f) == 1:
            j = jres(f, y)
            direct += e(Fraction(h * j + u * y, M))
    fb = inv(f % m, m) if m > 1 else 0
    mb = inv(m % f, f)
    K1 = kloos(u * fb, -h * fb, m)
    K2 = e(Fraction(u * mb, f)) * kloos(u * mb, -h * mb, f)
    counts["L3"] += 1
    ok = abs(direct - K1 * K2) < 1e-6 * (1 + abs(direct))
    for (a, b, q, K) in [(u * fb, -h * fb, m, K1), (u * mb, -h * mb, f, K2)]:
        bound = int(divisor_count(q)) * math.sqrt(math.gcd(math.gcd(a, b), q)) * math.sqrt(q)
        ok &= abs(K) <= bound + 1e-9
        maxratio = max(maxratio, abs(K) / bound)
    if u == 0:
        # Ramanujan sums c_q(h)
        def ram(q, hh):
            return sum(dd * __import__('sympy').mobius(q // dd) for dd in divisors(q) if hh % dd == 0)
        ok &= abs(direct - ram(m, h) * ram(f, h)) < 1e-6
    if not ok:
        fails["L3"] += 1
        print("L3 FAIL", f, h, u, direct, K1 * K2)
print("L3 cases", counts["L3"], "fails", fails["L3"], "max |K|/bound", round(maxratio, 3))

# ---------------- L4 ----------------
for trial in range(300):
    while True:
        d = random.randint(3, 20000)
        if sqfree(d) and math.gcd(d, int(totient(d))) == 1 and int(totient(d)) > 1:
            break
    ph = int(totient(d))
    sols = [k for k in range(1, ph) if (d * k - 1) % ph == 0]
    counts["L4"] += 1
    if sols != [rL(d)]:
        fails["L4"] += 1
        print("L4 FAIL", d, sols, rL(d))
print("L4 cases", counts["L4"], "fails", fails["L4"])

# ---------------- L5 / L6 ----------------
def per_f_bound(f, P, eta):
    """Step-5 bound of Lemma W_L (explicit constants), H = ceil(1/eta)."""
    m = int(totient(f))
    M = f * m
    H = math.ceil(1 / eta)
    if eta * M < 1:
        return 0.0
    tq = int(divisor_count(M))
    term = 2 * eta * (P + 1) + 4 * tq * (1 + math.log(H)) * (
        P / M + int(divisor_count(f)) * int(divisor_count(m)) * math.sqrt(M) * (1 + math.log(M)))
    return term


worst5 = 0.0
for trial in range(120):
    f = rand_f(2, 400)
    m = int(totient(f))
    M = f * m
    P = random.randint(50, 20000)
    eta = random.choice([0.5, 0.1, 0.02, 0.005, 1.0 / (M + 1), 3.0 / M])
    J = math.floor(eta * M)
    cnt = 0
    cnt_primes = 0
    for y in range(P, 2 * P + 1):
        if math.gcd(y, m) == 1 and math.gcd(y - 1, f) == 1:
            j = jres(f, y)
            if j <= eta * M:
                cnt += 1
                if isprime(y) and f % y and m % y:
                    # also check the r_L form of the condition
                    d = f * y
                    assert Fraction(rL(d), m * (y - 1)) >= Fraction(j, M)
                    cnt_primes += 1
    b5 = J * (P / M + 1)
    counts["L5"] += 1
    counts["L6"] += 1
    if cnt > b5 + 1e-9 or (eta * M < 1 and cnt):
        fails["L5"] += 1
        print("L5 FAIL", f, P, eta, cnt, b5)
    b6 = per_f_bound(f, P, eta)
    if cnt > b6 + 1e-9:
        fails["L6"] += 1
        print("L6 FAIL", f, P, eta, cnt, b6)
    if b5 > 0:
        worst5 = max(worst5, cnt / b5)
print("L5 cases", counts["L5"], "fails", fails["L5"], "max count/bound", round(worst5, 3))
print("L6 cases", counts["L6"], "fails", fails["L6"])

# ---------------- L7 ----------------
for trial in range(200):
    K = random.randint(2, 7)
    c = 3 * K
    qs = []
    prod = 1
    q = 2
    while len(qs) < K:
        lim = c * prod
        # random prime in (q, lim], biased towards the top end to stress the hypothesis
        if lim <= q + 1:
            break
        lo = max(q + 1, lim // 2) if random.random() < 0.5 else q + 1
        p = nextprime(random.randint(lo, lim) - 1)
        if p > lim:
            p = nextprime(q)
            if p > lim:
                break
        q = p
        qs.append(q)
        prod *= q
    n = prod
    divs = [1]
    for qq in qs:
        divs = divs + [dd * qq for dd in divs]
    divs = sorted(divs)
    counts["L7"] += 1
    ok = True
    import bisect
    for _ in range(200):
        Y = math.exp(random.uniform(0, math.log(n)))
        i = bisect.bisect_right(divs, Y) - 1
        if not (divs[i] > Y / c):
            ok = False
    if not ok:
        fails["L7"] += 1
        print("L7 FAIL", qs)
print("L7 cases", counts["L7"], "fails", fails["L7"])
print("ALL FAILS", sum(fails.values()))
