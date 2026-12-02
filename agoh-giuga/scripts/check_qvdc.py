# Tests the stated claims of Lemma V (preprint Lemma 4.1), not a search:
# psi(y) = e(h (r f ybar^2 - ybar)/f^2), ybar = inverse of y mod f^2, f = Q1*Q2 squarefree.
# (V1) D(y) = psi(y + Q1 t) * conj(psi(y)) is periodic mod M = Q1*Q2^2, and its Q1-part
#      does not depend on r (we test: D_r(y)/D_{r'}(y) is periodic mod Q2^2).
# (V2) for gcd(t h, f) = 1: max_u |sum_{y mod M,(y(y+Q1 t),f)=1} D(y) e(u y/M)|
#      <= 3^{w(Q1)} 4^{w(Q2)} Q1^{1/2} Q2.
import cmath, math, random
from sympy import factorint
def e(x): return cmath.exp(2j*math.pi*x)
def psi(y, r, h, f):
    F2 = f*f; yb = pow(y, -1, F2)
    return e(((h*(r*f*yb*yb - yb)) % F2)/F2)
def w(n): return len(factorint(n))
random.seed(2)
cases = [(3,5),(5,7),(7,3),(3,35),(5,21),(15,7),(7,11),(11,13),(6,35),(35,6),(13,5),(2,15)]
bad1 = bad2 = 0; worst = 0
for Q1,Q2 in cases:
    f = Q1*Q2; M = Q1*Q2*Q2
    for _ in range(3):
        r = random.randrange(f); r2 = random.randrange(f)
        h = random.choice([k for k in range(1,50) if math.gcd(k,f)==1])
        t = random.choice([k for k in range(1,50) if math.gcd(k,f)==1])
        def D(y, rr):
            if math.gcd(y*(y+Q1*t), f) != 1: return 0
            return psi(y+Q1*t, rr, h, f)*psi(y, rr, h, f).conjugate()
        vals = [D(y, r) for y in range(2*M)]
        bad1 += any(abs(vals[y]-vals[y+M]) > 1e-9 for y in range(M))
        ratio = {}
        for y in range(M):
            a, b = D(y, r), D(y, r2)
            if abs(b) > 0.5:
                k = y % (Q2*Q2); q = a/b
                if k in ratio and abs(ratio[k]-q) > 1e-9: bad1 += 1; break
                ratio[k] = q
        mx = max(abs(sum(vals[y]*e(u*y/M) for y in range(M))) for u in range(M))
        bound = 3**w(Q1)*4**w(Q2)*math.sqrt(Q1)*Q2
        worst = max(worst, mx/bound); bad2 += mx > bound + 1e-6
print("V1 failures", bad1, " V2 failures", bad2, " max ratio to bound", round(worst,4))
