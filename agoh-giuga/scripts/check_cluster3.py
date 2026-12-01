# Tests the stated identities of the three-prime phase (preprint Section 10) (not a search; random instances only).
# (T1) r(f y1y2y3)/(f y1y2y3) == r_f*inv(e3)^2/f + inv(f^2 e2)/e3          (mod 1)
# (T2) inv(e2)/e3 + inv(e3)/e2 == 1/(e2 e3)                                 (mod 1)
# (T3) mod e2: inv(e3) == -(y1+y2) inv(y1y2)^2 == -inv(y3^2 (y1+y2)) == -inv((y1+y2)(y2+y3)(y1+y3))
#      and (y1+y2)(y2+y3)(y1+y3) == e1 e2 - e3 (symbolic)
# (T4) Q=[A,2B,C]=[y1+y3, 2y3, y2+y3]: det = e2; Q(1,0),Q(0,1),Q(1,-1) = y1+y3, y2+y3, y1+y2;
#      A*Q(x,y) == (A x + B y)^2 + t y^2 (symbolic), so Q == inv(A)(Ax+By)^2 mod t
# (T5) Lemma-W frame: inv(e2)/e3 == -inv(y2)/(y1y3)^2 + inv((y1+y3) y2^2)/(y1y3) + 1/(y2 (y1y3)^2)   (mod 1)
# (T6) (s,y3) frame: e2 = s y3 + y1(s-y1), 4 e2 = s(s+4y3) - (2y1-s)^2, and
#      inv(e2)/e3 == inv(y3^2 s)/e2 ... checked as: -inv(e3) == inv(y3^2 s) mod e2
# (T7) if k e2 - j e3 = 1 (f=1) then with C = k - j y1: (C y2 + k y1)(C y3 + k y1) = C + k^2 y1^2 (symbolic);
#      general f: A e3 + B e2 = 1, A = k f' - j f, B = k f, C = A y1 + B: (C y2 + B y1)(C y3 + B y1) = C + B^2 y1^2
# (T8) general-f shift in the (s,y3) frame (Prop 4.1):
#      psi_r(y) = e(h r inv(y3 m)^2/f + h inv(f m)^2/y3 - h inv(m)/(f^2 y3^2 s)),  m = y(s-y),
#      equals the true phase minus h/(f^2 y3^2 s m) when r = r_f; and D_tau = psi(y+f tau) conj psi(y)
#      is periodic mod f y3^2 s and independent of r.
# (T9) r(F) * (F/p) == 1 (mod p) for p | F squarefree.
import cmath, math, random
from fractions import Fraction as Fr
import sympy as sp
from sympy import factorint, primerange

def rr(d):
    ps = list(factorint(d)); dp = sum(d // p for p in ps)
    return pow(dp % d, -1, d) if d > 1 else 0
def sqf(n): return all(v == 1 for v in factorint(n).values())
def isint(q): return q.denominator == 1

random.seed(11)
primes = list(primerange(5, 600))
sqfs = [k for k in range(1, 4000) if sqf(k)]
bad = {k: 0 for k in ["T1", "T2", "T3", "T5", "T6", "T9"]}; n = 0
for _ in range(4000):
    y1, y2, y3 = random.sample(primes, 3)
    f = random.choice(sqfs)
    if math.gcd(f, y1 * y2 * y3) != 1: continue
    e2 = y1*y2 + y1*y3 + y2*y3; e3 = y1*y2*y3; d = f*e3; rf = rr(f) if f > 1 else 0
    t1 = Fr(rr(d), d) - (Fr(rf * pow(e3, -2, f), f) if f > 1 else 0) - Fr(pow(f*f*e2, -1, e3), e3)
    bad["T1"] += not isint(t1)
    bad["T2"] += not isint(Fr(pow(e2, -1, e3), e3) + Fr(pow(e3, -1, e2), e2) - Fr(1, e2*e3))
    i3 = pow(e3, -1, e2)
    bad["T3"] += (i3 + (y1+y2)*pow(y1*y2, -2, e2)) % e2 != 0
    bad["T3"] += (i3 + pow(y3*y3*(y1+y2), -1, e2)) % e2 != 0
    bad["T3"] += (i3 + pow((y1+y2)*(y2+y3)*(y1+y3), -1, e2)) % e2 != 0
    b = y1*y3; a = y1 + y3
    t5 = Fr(pow(e2, -1, e3), e3) - (-Fr(pow(y2, -1, b*b), b*b) + Fr(pow(a*y2*y2, -1, b), b) + Fr(1, y2*b*b))
    bad["T5"] += not isint(t5)
    s = y1 + y2
    bad["T6"] += e2 != s*y3 + y1*(s-y1) or 4*e2 != s*(s+4*y3) - (2*y1-s)**2
    bad["T6"] += (-i3 - pow(y3*y3*s, -1, e2)) % e2 != 0
    if f > 1:
        for p in factorint(f): bad["T9"] += (rf * (f // p)) % p != 1
    n += 1
print("random cases", n, "failures", bad)

Y1, Y2, Y3, k, j, A, B = sp.symbols('y1 y2 y3 k j A B')
E2 = Y1*Y2 + Y1*Y3 + Y2*Y3; E3 = Y1*Y2*Y3; E1 = Y1 + Y2 + Y3
print("T3 symbolic:", sp.expand((Y1+Y2)*(Y2+Y3)*(Y1+Y3) - (E1*E2 - E3)) == 0)
x, y = sp.symbols('x y'); QA, QB, QC = Y1+Y3, Y3, Y2+Y3
Q = QA*x**2 + 2*QB*x*y + QC*y**2
print("T4 symbolic: det", sp.expand(QA*QC - QB**2 - E2) == 0,
      "values", [sp.expand(Q.subs({x: u, y: v})) for (u, v) in [(1, 0), (0, 1), (1, -1)]],
      "rank-one", sp.expand(QA*Q - ((QA*x + QB*y)**2 + (QA*QC - QB**2)*y**2)) == 0)
C = k - j*Y1
lhs = (C*Y2 + k*Y1)*(C*Y3 + k*Y1) - (C + k**2*Y1**2)
print("T7 symbolic f=1:", sp.expand(lhs - C*(k*E2 - j*E3 - 1)) == 0)
Cg = A*Y1 + B
lhs = (Cg*Y2 + B*Y1)*(Cg*Y3 + B*Y1) - (Cg + B**2*Y1**2)
print("T7 symbolic general f:", sp.expand(lhs - Cg*(A*E3 + B*E2 - 1)) == 0)

# T8
def e(z): return cmath.exp(2j*math.pi*z)
def psi(yv, s, y3, f, r, h):
    m = yv*(s-yv)
    if math.gcd(m, f*y3*s) != 1: return 0
    M = f*f*y3*y3*s
    return e(Fr(h*r*pow(y3*m, -2, f) % f, f) + Fr(h*pow(f*m, -2, y3) % y3, y3) - Fr(h*pow(m, -1, M) % M, M))
b8 = 0; n8 = 0; b8true = 0
smallp = list(primerange(7, 60)); fl = [q for q in range(2, 40) if sqf(q) and math.gcd(q, 6) == 1]
for _ in range(40):
    f = random.choice(fl); y3 = random.choice([p for p in smallp if f % p]); s = random.choice(
        [q for q in range(11, 80) if math.gcd(q, 6*f*y3) == 1])
    h = random.choice([q for q in range(1, 20) if math.gcd(q, f*y3*s) == 1])
    tau = random.choice([q for q in range(1, 10) if math.gcd(q, f*y3*s) == 1])
    rf = rr(f); r2 = random.randrange(f)
    # true phase check at prime y1, y2 = s - y1 prime
    for y1v in range(2, s):
        y2v = s - y1v
        if sp.isprime(y1v) and sp.isprime(y2v) and len({y1v, y2v, y3}) == 3 and math.gcd(y1v*y2v, f*y3) == 1:
            d = f*y1v*y2v*y3
            true = Fr(h*rr(d), d) - Fr(h, f*f*y3*y3*s*y1v*y2v)
            val = psi(y1v, s, y3, f, rf, h)
            b8true += abs(val - e(true)) > 1e-8
    M = f*y3*y3*s
    D = lambda yv, r: psi(yv+f*tau, s, y3, f, r, h)*psi(yv, s, y3, f, r, h).conjugate()
    for yv in random.sample(range(M), min(M, 300)):
        b8 += abs(D(yv, rf) - D(yv+M, rf)) > 1e-8
        b8 += abs(D(yv, rf) - D(yv, r2)) > 1e-8
    n8 += 1
print("T8 cases", n8, "true-phase failures", b8true, "periodicity/r-independence failures", b8)
