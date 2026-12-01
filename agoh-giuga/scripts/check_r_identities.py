# Tests the stated identities in the preprint (Lemmas 2.8, 2.9, 3.1) (not a search):
# (I1) r(d)/d == sum_{q|d} inv(d/q mod q)^2 / q  (mod 1), r(d) = inverse of d' mod d
# (I2) for prime y not dividing f: r(fy)/(fy) == inv(y)^2 r(f)/f + inv(f)^2/y (mod 1)
# (I3) reciprocity form: == (r_f f ybar^2 - ybar)/f^2 + 1/(y f^2) (mod 1), ybar mod f^2
# (I4) |Ghat(u)| <= N_u / f for G(y)=e(h(r f ybar^2 - ybar)/f^2)  (y mod f^2, (y,f)=1)
# (I5) Giuga n, divisor d > sqrt(n): n == d * r(d)
import random, cmath, math
from fractions import Fraction as Fr
from sympy import factorint, primerange, isprime
def sqfree_primes(d):
    f = factorint(d); return list(f) if all(e == 1 for e in f.values()) else None
def deriv(d, ps): return sum(d // p for p in ps)
def r(d):
    ps = sqfree_primes(d); return pow(deriv(d, ps) % d, -1, d) if d > 1 else 0
random.seed(1); bad = 0; n1 = n2 = 0
for _ in range(20000):
    d = random.randrange(2, 10**7); ps = sqfree_primes(d)
    if not ps or len(ps) < 2: continue
    lhs = Fr(r(d), d); rhs = sum(Fr(pow(d // q, -2, q), q) for q in ps)
    bad += (lhs - rhs).denominator != 1; n1 += 1
    y = random.choice(list(primerange(2, 3000)))
    if d % y == 0: continue
    f = d; dy = f * y
    lhs = Fr(r(dy), dy); a = Fr(pow(y, -2, f) * r(f), f) + Fr(pow(f, -2, y), y)
    yb = pow(y, -1, f * f); b = Fr(r(f) * f * yb * yb - yb, f * f) + Fr(1, y * f * f)
    bad += (lhs - a).denominator != 1; bad += (lhs - b).denominator != 1; n2 += 1
print("I1 tested", n1, "I2/I3 tested", n2, "failures", bad)
# I4 on small f
worst = 0.0; cnt = 0
for f in [6, 10, 15, 21, 30, 35]:
    rf = r(f); Q = f * f
    for h in range(1, 4):
        ys = [y for y in range(Q) if math.gcd(y, f) == 1]
        for u in range(Q):
            s = sum(cmath.exp(2j * math.pi * ((h * (rf * f * pow(y, -2, Q) - pow(y, -1, Q)) - u * y) % Q) / Q) for y in ys) / Q
            Nu = sum(1 for y0 in range(f) if math.gcd(y0, f) == 1 and (h * pow(y0, -2, f) - u) % f == 0)
            worst = max(worst, abs(s) * f / max(Nu, 1e-9) if Nu else abs(s) * 1e9); cnt += 1
print("I4 cases", cnt, "max |Ghat|*f/N_u (<=1 expected; huge => nonzero where N_u=0)", round(worst, 6))
# I5 on known Giuga numbers
G = [30, 858, 1722, 66198, 2214408306, 24423128562, 432749205173838, 14737133470010574, 550843391309130318]
c5 = 0; b5 = 0
for n in G:
    ps = list(factorint(n)); from itertools import combinations
    for k in range(1, len(ps)):
        for S in combinations(ps, k):
            d = math.prod(S)
            if d * d > n: c5 += 1; b5 += (n != d * r(d))
print("I5 divisor checks", c5, "failures", b5)
