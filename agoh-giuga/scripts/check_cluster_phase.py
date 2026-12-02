# Tests stated identities/lemmas of the preprint, Section 5 (Proposition 5.1, Lemma 5.3) (not a search).
# (P1) r(f y1 y2)/(f y1 y2) == r_f*inv(m)^2/f + inv(f^2 s)/m  (mod 1), m=y1*y2, s=y1+y2
#      and an earlier (incorrect) version with inv(f^2 s^2) FAILS.
# (P2) reciprocity form: == r_f*inv(m)^2/f - inv(m)/(f^2 s) + 1/(f^2 s m)   (mod 1)
# (P3) inv(m) == -inv(y1)^2 (mod s)
# (P4) Lemma C1 (complete sums, fixed s, gcd(s,6)=1, gcd(h,fs)=1, gcd(f,s)>1 allowed, s squarefree-or-not, p odd>3):
#      max_u |sum_{y mod f^2 s} psi_s(y) e(uy/(f^2 s))| <= 4^{w(f)} 3^{w(s)} (f^2 s)^{1/2}
#      psi_s(y) = e(h(r f inv(m)^2 - ...)) written as e(h r inv(m)^2/f - h inv(m)/(f^2 s)), m=y(s-y)
# (P5) Lemma C2 (differenced by shift f*tau, gcd(tau h, f s)=1, gcd(f,s)=1, s squarefree):
#      D(y)=psi_s(y+f tau) conj psi_s(y) is periodic mod f s, independent of r mod f,
#      and max_u |sum_{y mod fs} D(y) e(uy/(fs))| <= 7^{w(f)} 7^{w(s)} (f s)^{1/2}
import cmath, math, random
import numpy as np
from fractions import Fraction as Fr
from sympy import factorint, primerange, isprime
def e(x): return cmath.exp(2j*math.pi*x)
def w(n): return len(factorint(n)) if n > 1 else 0
def sqf(n): return all(v == 1 for v in factorint(n).values())
def rr(d):
    ps = list(factorint(d)); dp = sum(d//p for p in ps)
    return pow(dp % d, -1, d) if d > 1 else 0
random.seed(5)
primes = list(primerange(5, 400))
bad1 = badsq = bad2 = bad3 = 0; tested = 0
for _ in range(4000):
    f = random.choice([k for k in range(2, 3000) if sqf(k)])
    y1, y2 = random.sample(primes, 2)
    if f % y1 == 0 or f % y2 == 0: continue
    d = f*y1*y2; m = y1*y2; s = y1+y2; rf = rr(f)
    lhs = Fr(rr(d), d)
    a = Fr(rf*pow(m, -2, f), f) + Fr(pow(f*f*s, -1, m), m)
    asq = Fr(rf*pow(m, -2, f), f) + Fr(pow(f*f*s*s, -1, m), m)
    b = Fr(rf*pow(m, -2, f), f) - Fr(pow(m, -1, f*f*s), f*f*s) + Fr(1, f*f*s*m)
    bad1 += (lhs-a).denominator != 1; badsq += (lhs-asq).denominator == 1
    bad2 += (lhs-b).denominator != 1
    bad3 += (pow(m, -1, s) + pow(y1, -2, s)) % s != 0
    tested += 1
print("P1/P2/P3 tested", tested, "failures (correct form)", bad1, "reciprocity", bad2, "mod s", bad3,
      "| squared form (fourier 2.5) agreed in", badsq, "cases")
def psi(y, s, f, r, h):
    m = y*(s-y)
    if math.gcd(m, f*s) != 1: return 0
    M = f*f*s
    return e(((h*r*pow(m, -2, f)) % f)/f - ((h*pow(m, -1, M)) % M)/M)
worst4 = worst5 = 0; b4 = b5 = bp = 0; n4 = n5 = 0
fs_list = [k for k in range(1, 60) if sqf(k) and math.gcd(k, 6) == 1]
for _ in range(200):
    f = random.choice(fs_list)
    s = random.choice([k for k in range(5, 120) if math.gcd(k, 6) == 1 and (_ % 2 == 0 or math.gcd(k, f) == 1)])
    h = random.choice([k for k in range(1, 30) if math.gcd(k, f*s) == 1]); r = random.randrange(max(f,1))
    M = f*f*s
    if M > 200000: continue
    vals = [psi(y, s, f, r, h) for y in range(M)]
    mx = np.abs(np.fft.fft(np.array(vals))).max()
    bound = 4**w(f)*3**w(s)*math.sqrt(M)
    worst4 = max(worst4, mx/bound); b4 += mx > bound+1e-6; n4 += 1
for _ in range(60):
    f = random.choice(fs_list); s = random.choice([k for k in range(5, 200) if math.gcd(k, 6*f) == 1 and sqf(k)])
    h = random.choice([k for k in range(1, 30) if math.gcd(k, f*s) == 1])
    tau = random.choice([k for k in range(1, 30) if math.gcd(k, f*s) == 1])
    r1, r2 = random.randrange(max(f,1)), random.randrange(max(f,1))
    M = f*s
    def D(y, r): return psi(y+f*tau, s, f, r, h)*psi(y, s, f, r, h).conjugate()
    vals = [D(y, r1) for y in range(2*M)]
    bp += any(abs(vals[y]-vals[y+M]) > 1e-9 for y in range(M))
    bp += any(abs(vals[y]-D(y, r2)) > 1e-9 for y in range(M))
    mx = np.abs(np.fft.fft(np.array(vals[:M]))).max()
    bound = 7**w(f)*7**w(s)*math.sqrt(M)
    worst5 = max(worst5, mx/bound); b5 += mx > bound+1e-6; n5 += 1
print("P4 cases", n4, "failures", b4, "max ratio", round(worst4, 3))
print("P5 cases", n5, "periodicity/r-independence failures", bp, "bound failures", b5, "max ratio", round(worst5, 3))
# (P6) three primes: r(y1y2y3)/(y1y2y3) == inv(e2)/e3, and inv(e3) == -(y1+y2) inv(y1y2)^2 (mod e2)
#      and e2 = det [[y1+y3, y3],[y3, y2+y3]]
b6 = 0; n6 = 0
for _ in range(3000):
    y1, y2, y3 = random.sample(primes, 3)
    e2 = y1*y2+y1*y3+y2*y3; e3 = y1*y2*y3
    b6 += (Fr(rr(e3), e3) - Fr(pow(e2, -1, e3), e3)).denominator != 1
    b6 += (pow(e3, -1, e2) + (y1+y2)*pow(y1*y2, -2, e2)) % e2 != 0
    b6 += (y1+y3)*(y2+y3) - y3*y3 != e2
    n6 += 1
print("P6 cases", n6, "failures", b6)
